module

/- Source paper attribution (adapted work):
   Adapted from Rong Chen (https://arxiv.org/abs/2609.26324); copyright (c) 2026 the author(s),
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2609_26324/README.md.
-/

public import Papers.arxiv_2609_26324.PartitionHooks
public import Papers.arxiv_2609_26324.QSeriesInequalities

/-!
# Explicit Weight-Preserving Combinatorial Injections (`arXiv:2609.26324v1`)

Formalization under standard Lean axioms of the Section 2 combinatorial injections and the
resulting proofs of all Section 1 main theorems and corollaries from Rong Chen, *Proofs of two
conjectures of Berkovich and Dhar on hook lengths* (`arXiv:2609.26324v1`).

## Main declarations

- `Nat.Partition.distinctThreeBound`, `Nat.Partition.hookTripleWeightSet`,
  `Nat.Partition.oddParamWeightSet`, `Nat.Partition.coeff_rhs_e2_eq_card_hookTripleWeightSet`,
  `Nat.Partition.coeff_lhs_e2_eq_card_oddParamWeightSet`: combinatorial sets $\mathcal{T}$ and
  $\mathcal{U}$ and their formal power series coefficient interpretations in $\mathbb{Z}[\![X]\!]$.
- `Nat.Partition.existsUnique_parity_decomp`, `Nat.Partition.phiInjection`,
  `Nat.Partition.phiInjection_mapsTo`, `Nat.Partition.phiInjection_injOn`,
  `Nat.Partition.card_hookTripleWeightSet_le_card_oddParamWeightSet`: parity decomposition and
  Glaisher-based weight-preserving injection $\varphi : \mathcal{T} \to \mathcal{U}$.
- `PowerSeries.qSeries_hookTwo_strengthened_combinatorial`,
  `PowerSeries.berkovich_dhar_coeff_conjecture_combinatorial`: combinatorial proofs of the
  strengthened coefficientwise $q$-series inequality and the Berkovich–Dhar conjecture over any
  ordered field.
- `Nat.Partition.alphaInjection`, `Nat.Partition.alphaInjection_mapsTo`,
  `Nat.Partition.alphaInjection_injOn`, `Nat.Partition.psiInjection`,
  `Nat.Partition.psiInjection_mapsTo`, `Nat.Partition.psiInjection_injOn`,
  `Nat.Partition.hookTwoPairInjection`, `Nat.Partition.card_distinctHookTwoPairs_two_mul_le`:
  explicit injections $\alpha : \mathcal{D} \to \mathcal{T}$, $\psi : \mathcal{U} \to \mathcal{O}$,
  and $\psi \circ \varphi \circ \alpha : \mathcal{D} \to \mathcal{O}$ on marked hook-two pairs.
- `Nat.Partition.sum_choose_two_distinctHookTwoCount_two_mul_le`,
  `Nat.Partition.sum_range_choose_two_distinctHookTwoCount_two_mul_le`,
  `Nat.Partition.berkovich_dhar_hook_pair_conjecture`,
  `Nat.Partition.berkovich_dhar_hook_pair_conjecture_range`,
  `Nat.Partition.sum_choose_two_distinctHookTwoCount_le_oddHookTwoCount_ceil_half`,
  `Nat.Partition.sum_choose_two_hookCount_distincts_le_odds_of_le`: strengthened hook-pair
  inequality, Berkovich–Dhar hook-pair conjecture, and common largest-part bound inequalities.

## Source correspondence

Corresponds to `d-b_conj.tex` (`arXiv:2609.26324v1`):
- Section 2, `\eqref{wt}`: `Nat.Partition.distinctThreeBound`, `Nat.Partition.hookTripleWeightSet`,
  `Nat.Partition.oddParamWeightSet`, `Nat.Partition.coeff_rhs_e2_eq_card_hookTripleWeightSet`,
  `Nat.Partition.coeff_lhs_e2_eq_card_oddParamWeightSet`.
- Section 2, `\eqref{par}`, $\varphi$,  (`\eqref{e2}`), and  (,
  `\eqref{e1}`): `Nat.Partition.existsUnique_parity_decomp`, `Nat.Partition.phiInjection`,
  `Nat.Partition.phiInjection_mapsTo`, `Nat.Partition.phiInjection_injOn`,
  `Nat.Partition.card_hookTripleWeightSet_le_card_oddParamWeightSet`,
  `PowerSeries.qSeries_hookTwo_strengthened_combinatorial`,
  `PowerSeries.berkovich_dhar_coeff_conjecture_combinatorial`.
- Section 2, $\alpha$ (`\eqref{map}`, `\eqref{enc}`) and $\psi$, and Section 1
  (`\eqref{e4}`), , and common largest-part bound:
  `Nat.Partition.alphaInjection`, `Nat.Partition.alphaInjection_mapsTo`,
  `Nat.Partition.alphaInjection_injOn`, `Nat.Partition.psiInjection`,
  `Nat.Partition.psiInjection_mapsTo`, `Nat.Partition.psiInjection_injOn`,
  `Nat.Partition.hookTwoPairInjection`, `Nat.Partition.card_distinctHookTwoPairs_two_mul_le`,
  `Nat.Partition.sum_choose_two_distinctHookTwoCount_two_mul_le`,
  `Nat.Partition.sum_range_choose_two_distinctHookTwoCount_two_mul_le`,
  `Nat.Partition.berkovich_dhar_hook_pair_conjecture`,
  `Nat.Partition.berkovich_dhar_hook_pair_conjecture_range`,
  `Nat.Partition.sum_choose_two_distinctHookTwoCount_le_oddHookTwoCount_ceil_half`,
  `Nat.Partition.sum_choose_two_hookCount_distincts_le_odds_of_le`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset PowerSeries

namespace Nat.Partition

/-! ### Section 1: Combinatorial Sets `𝒯` and `𝒰` and Generating-Series Coefficients -/

private theorem mem_distincts_iff_nodup {n : ℕ} {p : n.Partition} :
    p ∈ distincts n ↔ p.parts.Nodup := by simp [distincts]
/-- The finset of partitions of `m` into distinct parts in `[3, M]`. -/
def distinctThreeBound (M m : ℕ) : Finset m.Partition :=
  (distincts m).filter fun p ↦ ∀ x ∈ p.parts, 3 ≤ x ∧ x ≤ M
/-- Definitional formula for `Nat.Partition.distinctThreeBound`. -/
theorem distinctThreeBound_def (M m : ℕ) :
    distinctThreeBound M m = (distincts m).filter fun p ↦ ∀ x ∈ p.parts, 3 ≤ x ∧ x ≤ M := by rfl
@[simp, grind =] theorem mem_distinctThreeBound {M m : ℕ} {p : m.Partition} :
    p ∈ distinctThreeBound M m ↔ p ∈ distincts m ∧ ∀ x ∈ p.parts, 3 ≤ x ∧ x ≤ M := by
  simp [distinctThreeBound_def]
/-- Monotonicity of `distinctThreeBound M m` in the upper bound `M`. -/
theorem distinctThreeBound_mono {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (m : ℕ) :
    distinctThreeBound M₁ m ⊆ distinctThreeBound M₂ m := fun _ hp ↦
  mem_distinctThreeBound.mpr ⟨(mem_distinctThreeBound.mp hp).1,
    fun x hx ↦ ⟨((mem_distinctThreeBound.mp hp).2 x hx).1,
      ((mem_distinctThreeBound.mp hp).2 x hx).2.trans hM⟩⟩
private def tripleWeightSetAux (M B w : ℕ) : Finset ((Σ m : ℕ, m.Partition) × ℕ × ℕ) :=
  (((Finset.range (w + 1)).sigma (distinctThreeBound M)) ×ˢ
    (Finset.range B ×ˢ Finset.range B)).filter
    fun t ↦ t.2.1 ≤ t.2.2 ∧ t.1.1 + 1 + t.2.1 + t.2.2 = w

private theorem mem_tripleWeightSetAux {M B w : ℕ} {t : (Σ m : ℕ, m.Partition) × ℕ × ℕ} :
    t ∈ tripleWeightSetAux M B w ↔
      t.1.2 ∈ distinctThreeBound M t.1.1 ∧ t.2.1 ≤ t.2.2 ∧ t.2.2 < B ∧
        t.1.1 + 1 + t.2.1 + t.2.2 = w := by
  simp only [tripleWeightSetAux, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma,
    Finset.mem_range]
  exact ⟨fun ⟨⟨⟨_, hμ⟩, _, hb⟩, hab, hw⟩ ↦ ⟨hμ, hab, hb, hw⟩,
    fun ⟨hμ, hab, hb, hw⟩ ↦ ⟨⟨⟨by omega, hμ⟩, by omega, hb⟩, hab, hw⟩⟩

/-- The finset $\mathcal{T}$ of triples `(⟨m, μ⟩, a, b)` at weight `w`, where `μ` has distinct
parts in `[3, 2 * L - 2]`, `0 ≤ a ≤ b < 2 * L - 3` (`b ≤ 2 * L - 4` for `2 ≤ L`), and
`m + 1 + a + b = w`. -/
def hookTripleWeightSet (L w : ℕ) : Finset ((Σ m : ℕ, m.Partition) × ℕ × ℕ) :=
  tripleWeightSetAux (2 * L - 2) (2 * L - 3) w
/-- Definitional formula for `Nat.Partition.hookTripleWeightSet`. -/
theorem hookTripleWeightSet_def (L w : ℕ) : hookTripleWeightSet L w =
      (((Finset.range (w + 1)).sigma (distinctThreeBound (2 * L - 2))) ×ˢ
        (Finset.range (2 * L - 3) ×ˢ Finset.range (2 * L - 3))).filter
        fun t ↦ t.2.1 ≤ t.2.2 ∧ t.1.1 + 1 + t.2.1 + t.2.2 = w := by rfl
@[simp, grind =] theorem mem_hookTripleWeightSet {L w : ℕ} {t : (Σ m : ℕ, m.Partition) × ℕ × ℕ} :
    t ∈ hookTripleWeightSet L w ↔ t.1.2 ∈ distinctThreeBound (2 * L - 2) t.1.1 ∧
      t.2.1 ≤ t.2.2 ∧ t.2.2 < 2 * L - 3 ∧ t.1.1 + 1 + t.2.1 + t.2.2 = w := mem_tripleWeightSetAux

private def oddLeftSetAux (K I w : ℕ) : Finset ((Σ m : ℕ, m.Partition) × ℕ) :=
  (((Finset.range (w + 1)).sigma (boundedOdds K)) ×ˢ Finset.range I).filter
    fun x ↦ x.1.1 + 2 * x.2 = w
private def oddRightSetAux (K D w : ℕ) : Finset ((Σ m : ℕ, m.Partition) × ℕ × ℕ) :=
  (((Finset.range (w + 1)).sigma (boundedOdds K)) ×ˢ (Finset.range D ×ˢ Finset.range D)).filter
    fun y ↦ y.2.1 ≤ y.2.2 ∧ y.1.1 + 3 + 2 * y.2.1 + 2 * y.2.2 = w
private def oddWeightSetAux (K I D w : ℕ) :
    Finset (((Σ m : ℕ, m.Partition) × ℕ) ⊕ ((Σ m : ℕ, m.Partition) × ℕ × ℕ)) :=
  (oddLeftSetAux K I w).disjSum (oddRightSetAux K D w)
private theorem mem_oddWeightSetAux {K I D w : ℕ}
    {z : ((Σ m : ℕ, m.Partition) × ℕ) ⊕ ((Σ m : ℕ, m.Partition) × ℕ × ℕ)} :
    z ∈ oddWeightSetAux K I D w ↔
      match z with
      | Sum.inl x => x.1.2 ∈ boundedOdds K x.1.1 ∧ x.2 < I ∧ x.1.1 + 2 * x.2 = w
      | Sum.inr y => y.1.2 ∈ boundedOdds K y.1.1 ∧ y.2.1 ≤ y.2.2 ∧ y.2.2 < D ∧
          y.1.1 + 3 + 2 * y.2.1 + 2 * y.2.2 = w := by
  cases z with
  | inl x =>
    simp only [oddWeightSetAux, Finset.inl_mem_disjSum, oddLeftSetAux, Finset.mem_filter,
      Finset.mem_product, Finset.mem_sigma, Finset.mem_range]
    exact ⟨fun ⟨⟨⟨_, hπ⟩, hi⟩, hw⟩ ↦ ⟨hπ, hi, hw⟩, fun ⟨hπ, hi, hw⟩ ↦ ⟨⟨⟨by omega, hπ⟩, hi⟩, hw⟩⟩
  | inr y =>
    simp only [oddWeightSetAux, Finset.inr_mem_disjSum, oddRightSetAux, Finset.mem_filter,
      Finset.mem_product, Finset.mem_sigma, Finset.mem_range]
    exact ⟨fun ⟨⟨⟨_, hπ⟩, _, hd⟩, hcd, hw⟩ ↦ ⟨hπ, hcd, hd, hw⟩,
      fun ⟨hπ, hcd, hd, hw⟩ ↦ ⟨⟨⟨by omega, hπ⟩, by omega, hd⟩, hcd, hw⟩⟩
/-- The finset $\mathcal{U}$ at weight `w`: disjoint union of `Sum.inl (⟨m, π⟩, i)` with
`π ∈ boundedOdds (L - 1) m`, `i < L - 1` (`i ≤ L - 2` for `2 ≤ L`), and `m + 2 * i = w`, and
`Sum.inr (⟨m, π⟩, c, d)` with `π ∈ boundedOdds (L - 1) m`, `c ≤ d < L - 2` (`d ≤ L - 3` for
`3 ≤ L`, empty for `L ≤ 2`), and `m + 3 + 2 * c + 2 * d = w`. -/
def oddParamWeightSet (L w : ℕ) :
    Finset (((Σ m : ℕ, m.Partition) × ℕ) ⊕ ((Σ m : ℕ, m.Partition) × ℕ × ℕ)) :=
  oddWeightSetAux (L - 1) (L - 1) (L - 2) w
/-- Definitional formula for `Nat.Partition.oddParamWeightSet`. -/
theorem oddParamWeightSet_def (L w : ℕ) : oddParamWeightSet L w =
      ((((Finset.range (w + 1)).sigma (boundedOdds (L - 1))) ×ˢ Finset.range (L - 1)).filter
        fun x ↦ x.1.1 + 2 * x.2 = w).disjSum
      ((((Finset.range (w + 1)).sigma (boundedOdds (L - 1))) ×ˢ
        (Finset.range (L - 2) ×ˢ Finset.range (L - 2))).filter
        fun y ↦ y.2.1 ≤ y.2.2 ∧ y.1.1 + 3 + 2 * y.2.1 + 2 * y.2.2 = w) := by rfl
@[simp, grind =] theorem mem_oddParamWeightSet {L w : ℕ}
    {z : ((Σ m : ℕ, m.Partition) × ℕ) ⊕ ((Σ m : ℕ, m.Partition) × ℕ × ℕ)} :
    z ∈ oddParamWeightSet L w ↔ match z with
      | Sum.inl x => x.1.2 ∈ boundedOdds (L - 1) x.1.1 ∧ x.2 < L - 1 ∧ x.1.1 + 2 * x.2 = w
      | Sum.inr y => y.1.2 ∈ boundedOdds (L - 1) y.1.1 ∧ y.2.1 ≤ y.2.2 ∧ y.2.2 < L - 2 ∧
          y.1.1 + 3 + 2 * y.2.1 + 2 * y.2.2 = w := mem_oddWeightSetAux
private def erasePart {m u : ℕ} (p : m.Partition) (hu : u ∈ p.parts) (hum : u ≤ m) :
    (m - u).Partition := ⟨p.parts.erase u, fun hx ↦ p.parts_pos (Multiset.mem_of_mem_erase hx), by
  have hcons : (u ::ₘ p.parts.erase u).sum = m := by rw [Multiset.cons_erase hu, p.parts_sum]
  rw [Multiset.sum_cons] at hcons; omega⟩
private theorem adjoin_singleton_erasePart {m u : ℕ} (p : m.Partition) (hu : u ∈ p.parts)
    (hum : u ≤ m) (hpos : ∀ x ∈ ({u} : Multiset ℕ), 0 < x)
    (hsum : (m - u) + ({u} : Multiset ℕ).sum = m) :
    (erasePart p hu hum).adjoinPartsOfEq {u} hpos hsum = p :=
  Nat.Partition.ext (by rw [adjoinPartsOfEq_parts, erasePart, add_comm, Multiset.singleton_add]
                        exact Multiset.cons_erase hu)

private theorem card_filter_mem_parts_eq {m u : ℕ} (hu_pos : 0 < u) (S : Finset m.Partition)
    (T : Finset (m - u).Partition)
    (hadj : ∀ q ∈ T, ∀ hpos hsum, q.adjoinPartsOfEq {u} hpos hsum ∈ S)
    (hera : ∀ p ∈ S, (hu : u ∈ p.parts) → (hum : u ≤ m) → erasePart p hu hum ∈ T) :
    #{p ∈ S | u ∈ p.parts} = if u ≤ m then #T else 0 := by
  split_ifs with hum
  · symm
    have hpos : ∀ x ∈ ({u} : Multiset ℕ), 0 < x := fun _ h ↦ (Multiset.mem_singleton.mp h) ▸ hu_pos
    have hsum : (m - u) + ({u} : Multiset ℕ).sum = m := by simp; omega
    refine Finset.card_bij (fun q _ ↦ q.adjoinPartsOfEq {u} hpos hsum)
      (fun q hq ↦ Finset.mem_filter.mpr ⟨hadj q hq hpos hsum, by rw [adjoinPartsOfEq_parts]; simp⟩)
      (fun _ _ _ _ heq ↦ eq_of_adjoinPartsOfEq_eq heq) fun p hp ↦ ?_
    obtain ⟨hpS, hmem⟩ := Finset.mem_filter.mp hp
    exact ⟨erasePart p hmem hum, hera p hpS hmem hum,
      adjoin_singleton_erasePart p hmem hum hpos hsum⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro p hp
    have := p.le_of_mem_parts (Finset.mem_filter.mp hp).2; omega

private theorem coeff_qPochhammer_neg_X_cube_eq_card_distinctThreeBound (k m : ℕ) :
    PowerSeries.coeff m
        (QAnalogue.qPochhammer (-(PowerSeries.X : ℤ⟦X⟧) ^ 3) PowerSeries.X k) =
      (#(distinctThreeBound (k + 2) m) : ℤ) := by
  induction k generalizing m with
  | zero =>
    rw [QAnalogue.qPochhammer_zero, PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 : distinctThreeBound 2 0 = {default} := by
        ext p; rw [mem_distinctThreeBound, Finset.mem_singleton, Subsingleton.elim p default]
        simp [mem_distincts_iff_nodup]
      simp [h0]
    · have hemp : distinctThreeBound 2 m = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero (s := p.parts) fun h0 ↦ by
          have hs := p.parts_sum; rw [h0, Multiset.sum_zero] at hs; omega
        have := (mem_distinctThreeBound.mp hp).2 x hx; omega
      simp [hm.ne', hemp]
  | succ k ih =>
    have hstep : QAnalogue.qPochhammer (-(PowerSeries.X : ℤ⟦X⟧) ^ 3) PowerSeries.X (k + 1) =
        QAnalogue.qPochhammer (-PowerSeries.X ^ 3) PowerSeries.X k *
          (1 + PowerSeries.X ^ (k + 3)) := by rw [QAnalogue.qPochhammer_succ_right]; ring
    rw [hstep, mul_add, mul_one, map_add, PowerSeries.coeff_mul_X_pow', ih]
    have hsplit := (Finset.card_filter_add_card_filter_not
      (s := distinctThreeBound (k + 1 + 2) m) (fun p ↦ k + 3 ∈ p.parts)).symm
    have hneg : {p ∈ distinctThreeBound (k + 1 + 2) m | ¬ k + 3 ∈ p.parts} =
        distinctThreeBound (k + 2) m := by
      ext p; simp only [Finset.mem_filter, mem_distinctThreeBound]
      refine ⟨fun ⟨⟨hd, hbd⟩, hnot⟩ ↦ ⟨hd, fun x hx ↦ ?_⟩,
        fun ⟨hd, hbd⟩ ↦ ⟨⟨hd, fun x hx ↦ ⟨(hbd x hx).1, by have := (hbd x hx).2; omega⟩⟩,
          fun hmem ↦ by have := (hbd _ hmem).2; omega⟩⟩
      have hx_ne : x ≠ k + 3 := fun heq ↦ hnot (heq ▸ hx)
      have := hbd x hx; omega
    have hpos_card : #{p ∈ distinctThreeBound (k + 1 + 2) m | k + 3 ∈ p.parts} =
        if k + 3 ≤ m then #(distinctThreeBound (k + 2) (m - (k + 3))) else 0 := by
      refine card_filter_mem_parts_eq (by omega) _ _ (fun q hq _ _ ↦ ?_) (fun p hp hmem _ ↦ ?_)
      · obtain ⟨hqd, hqbd⟩ := mem_distinctThreeBound.mp hq
        rw [mem_distincts_iff_nodup] at hqd
        have hnot : k + 3 ∉ q.parts := fun hx ↦ by have := (hqbd _ hx).2; omega
        refine mem_distinctThreeBound.mpr ⟨?_, fun x hx ↦ ?_⟩
        · rw [mem_distincts_iff_nodup, adjoinPartsOfEq_parts, Multiset.nodup_add]
          exact ⟨hqd, Multiset.nodup_singleton _, Multiset.disjoint_left.mpr fun {x} hx1 hx2 ↦
            hnot ((Multiset.mem_singleton.mp hx2) ▸ hx1)⟩
        · rw [adjoinPartsOfEq_parts, Multiset.mem_add, Multiset.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact ⟨(hqbd x hx).1, by have := (hqbd x hx).2; omega⟩
          · omega
      · obtain ⟨hpd, hpbd⟩ := mem_distinctThreeBound.mp hp; rw [mem_distincts_iff_nodup] at hpd
        refine mem_distinctThreeBound.mpr ⟨mem_distincts_iff_nodup.mpr (hpd.erase _), fun x hx ↦ ?_⟩
        change x ∈ p.parts.erase (k + 3) at hx
        have hcnt : (p.parts.erase (k + 3)).count (k + 3) = 0 := by
          rw [Multiset.count_erase_self]
          have := Multiset.nodup_iff_count_le_one.mp hpd (k + 3); omega
        have hne : x ≠ k + 3 := fun heq ↦ (Multiset.count_pos.mpr (heq ▸ hx)).ne' hcnt
        have := hpbd x (Multiset.mem_of_mem_erase hx); omega
    rw [hsplit, hneg, hpos_card, Nat.cast_add, add_comm]; congr 1; split_ifs with hkm <;> simp [ih]

private theorem coeff_ringInverse_qPochhammer_odd_eq_card_boundedOdds (k m : ℕ) :
    PowerSeries.coeff m
        (Ring.inverse (QAnalogue.qPochhammer (PowerSeries.X : ℤ⟦X⟧) (PowerSeries.X ^ 2) k)) =
      (#(boundedOdds k m) : ℤ) := by
  induction k generalizing m with
  | zero =>
    rw [QAnalogue.qPochhammer_zero, Ring.inverse_one, PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hemp : boundedOdds 0 m = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero (s := p.parts) fun h0 ↦ by
          have hs := p.parts_sum; rw [h0, Multiset.sum_zero] at hs; omega
        have := p.parts_pos hx; have := (mem_boundedOdds.mp hp).2 x hx; omega
      simp [hm.ne', hemp]
  | succ k ih =>
    set G₀ : ℤ⟦X⟧ := Ring.inverse (QAnalogue.qPochhammer PowerSeries.X (PowerSeries.X ^ 2) k)
    set G : ℤ⟦X⟧ := Ring.inverse (QAnalogue.qPochhammer PowerSeries.X (PowerSeries.X ^ 2) (k + 1))
    have hrec : G = G₀ + G * PowerSeries.X ^ (2 * k + 1) := by
      have hstep : QAnalogue.qPochhammer (PowerSeries.X : ℤ⟦X⟧) (PowerSeries.X ^ 2) (k + 1) =
          QAnalogue.qPochhammer PowerSeries.X (PowerSeries.X ^ 2) k *
            (1 - PowerSeries.X ^ (2 * k + 1)) := by rw [QAnalogue.qPochhammer_succ_right]; ring
      have huP : IsUnit (QAnalogue.qPochhammer (PowerSeries.X : ℤ⟦X⟧) (PowerSeries.X ^ 2) k) :=
        PowerSeries.isUnit_qPochhammer_X _ _
      have huQ : IsUnit (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * k + 1)) := by
        simpa only [QAnalogue.qPochhammer_one] using
          PowerSeries.isUnit_qPochhammer_X_pow (R := ℤ) (q := 0) (m := 1) (by omega : 1 ≤ 2 * k + 1)
      have hmul : G * (1 - PowerSeries.X ^ (2 * k + 1)) = G₀ := by
        change Ring.inverse (QAnalogue.qPochhammer PowerSeries.X (PowerSeries.X ^ 2) (k + 1)) * _ =
          G₀
        rw [hstep, Ring.inverse_mul (Or.inl huP), mul_comm _ G₀, mul_assoc,
          Ring.inverse_mul_cancel _ huQ, mul_one]
      rw [mul_sub, mul_one] at hmul; exact sub_eq_iff_eq_add.mp hmul
    induction m using Nat.strong_induction_on with
    | ind m ihm =>
      have hcoeff := congrArg (PowerSeries.coeff m) hrec
      rw [map_add, PowerSeries.coeff_mul_X_pow', ih m] at hcoeff
      rw [hcoeff]
      have hsplit := (Finset.card_filter_add_card_filter_not
        (s := boundedOdds (k + 1) m) (fun p ↦ 2 * k + 1 ∈ p.parts)).symm
      have hneg : {p ∈ boundedOdds (k + 1) m | ¬ 2 * k + 1 ∈ p.parts} = boundedOdds k m := by
        ext p; simp only [Finset.mem_filter, mem_boundedOdds_iff_odd_and_le]
        refine ⟨fun ⟨hp, hnot⟩ x hx ↦ ?_, fun hp ↦ ⟨fun x hx ↦ ?_, fun hm' ↦ ?_⟩⟩
        · obtain ⟨⟨r, hr⟩, hle⟩ := hp x hx
          have hne : x ≠ 2 * k + 1 := fun heq ↦ hnot (heq ▸ hx)
          exact ⟨⟨r, hr⟩, by omega⟩
        · exact ⟨(hp x hx).1, by have := (hp x hx).2; omega⟩
        · have := (hp _ hm').2; omega
      have hpos_card : #{p ∈ boundedOdds (k + 1) m | 2 * k + 1 ∈ p.parts} =
          if 2 * k + 1 ≤ m then #(boundedOdds (k + 1) (m - (2 * k + 1))) else 0 :=
        card_filter_mem_parts_eq (by omega) _ _
          (fun _ hq hpos hsum ↦ adjoinPartsOfEq_mem_boundedOdds le_rfl hq hpos
            (fun x hx ↦ by rw [Multiset.mem_singleton.mp hx]; exact ⟨⟨k, rfl⟩, by omega⟩) hsum)
          (fun _ hp _ _ ↦ mem_boundedOdds_iff_odd_and_le.mpr fun x hx ↦
            mem_boundedOdds_iff_odd_and_le.mp hp x (Multiset.mem_of_mem_erase hx))
      rw [hsplit, hneg, hpos_card, Nat.cast_add, add_comm]
      congr 1; split_ifs with hkm
      · rw [ihm (m - (2 * k + 1)) (by omega)]
      · simp

private theorem card_sigma_add_eq (w k : ℕ) (B : ∀ m : ℕ, Finset m.Partition) :
    #(((Finset.range (w + 1)).sigma B).filter fun s ↦ s.1 + k = w) =
      if k ≤ w then #(B (w - k)) else 0 := by
  have hflt : (((Finset.range (w + 1)).sigma B).filter fun s ↦ s.1 + k = w) =
      ((Finset.range (w + 1)).filter fun m : ℕ ↦ m + k = w).sigma B := by
    ext s; simp only [Finset.mem_filter, Finset.mem_sigma]; tauto
  rw [hflt, Finset.card_sigma]; split_ifs with hkw
  · have hsing : ((Finset.range (w + 1)).filter fun m : ℕ ↦ m + k = w) = {w - k} := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
    rw [hsing, Finset.sum_singleton]
  · refine Finset.sum_eq_zero fun m hm ↦ ?_; rw [Finset.mem_filter] at hm; omega

private theorem card_sigma_product_filter {α : Type*} (w : ℕ)
    (B : ∀ m, Finset m.Partition) (P : Finset α) (wt : α → ℕ) :
    #(((Finset.range (w + 1)).sigma B ×ˢ P).filter fun x ↦ x.1.1 + wt x.2 = w) =
      ∑ y ∈ P, if wt y ≤ w then #(B (w - wt y)) else 0 := by classical
  let S := ((Finset.range (w + 1)).sigma B ×ˢ P).filter fun x ↦ x.1.1 + wt x.2 = w
  have hmaps : Set.MapsTo (Prod.snd : (Σ m : ℕ, m.Partition) × α → α) (↑S) (↑P) := fun x hx ↦
    Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1).2
  refine (Finset.card_eq_sum_card_fiberwise hmaps).trans (Finset.sum_congr rfl fun y hy ↦ ?_)
  rw [← card_sigma_add_eq w (wt y) B]; refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
  · intro x hx; simp only [S, Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨hx.1.1.1, hx.2 ▸ hx.1.2⟩
  · exact fun _ hx₁ _ hx₂ h1 ↦
      Prod.ext h1 ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
  · intro s hs; obtain ⟨hs_mem, hs_wt⟩ := Finset.mem_filter.mp hs
    exact ⟨(s, y), Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs_mem, hy⟩, hs_wt⟩, rfl⟩, rfl⟩

private theorem sum_upper_triangle {R : Type*} [AddCommMonoid R] (B : ℕ) (f : ℕ × ℕ → R) :
    (∑ y ∈ (Finset.range B ×ˢ Finset.range B).filter (fun y ↦ y.1 ≤ y.2), f y) =
      ∑ a ∈ Finset.range B, ∑ b ∈ Finset.Ico a B, f (a, b) := by
  have hset : (Finset.range B ×ˢ Finset.range B).filter (fun y ↦ y.1 ≤ y.2) =
      (Finset.range B).biUnion fun a ↦ (Finset.Ico a B).image (a, ·) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
    exact ⟨fun ⟨⟨_, hb⟩, hab⟩ ↦ ⟨a, by omega, b, ⟨hab, hb⟩, rfl, rfl⟩,
      fun ⟨a', _, b', ⟨hab, hb⟩, ha, hbe⟩ ↦ ⟨⟨by omega, by omega⟩, by omega⟩⟩
  rw [hset, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2
  · intro a₁ _ a₂ _ hne
    refine Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ ?_
    rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

private theorem coeff_tripleWeightSetAux {M B : ℕ} (hM : 2 ≤ M) (w : ℕ) :
    PowerSeries.coeff w
        ((PowerSeries.X : ℤ⟦X⟧) * QAnalogue.qBinom PowerSeries.X (B + 1) 2 *
          QAnalogue.qPochhammer (-PowerSeries.X ^ 3) PowerSeries.X (M - 2)) =
      (#(tripleWeightSetAux M B w) : ℤ) := by
  set F : ℤ⟦X⟧ := QAnalogue.qPochhammer (-PowerSeries.X ^ 3) PowerSeries.X (M - 2)
  have hF : ∀ m, PowerSeries.coeff m F = (#(distinctThreeBound M m) : ℤ) := fun m ↦ by
    simpa [F, Nat.sub_add_cancel hM] using
      coeff_qPochhammer_neg_X_cube_eq_card_distinctThreeBound (M - 2) m
  rw [QAnalogue.qBinom_two_right_eq_sum, Nat.add_sub_cancel, Finset.mul_sum, Finset.sum_mul,
    map_sum]
  have hflt : tripleWeightSetAux M B w =
      (((Finset.range (w + 1)).sigma (distinctThreeBound M)) ×ˢ
        ((Finset.range B ×ˢ Finset.range B).filter fun y ↦ y.1 ≤ y.2)).filter
        fun t ↦ t.1.1 + (1 + t.2.1 + t.2.2) = w := by
    ext t; simp only [tripleWeightSetAux, Finset.mem_filter, Finset.mem_product]
    exact ⟨fun ⟨⟨hs, hy⟩, hab, hw⟩ ↦ ⟨⟨hs, hy, hab⟩, by omega⟩,
      fun ⟨⟨hs, hy, hab⟩, hw⟩ ↦ ⟨⟨hs, hy⟩, hab, by omega⟩⟩
  rw [hflt, card_sigma_product_filter w (distinctThreeBound M) _ (fun y : ℕ × ℕ ↦ 1 + y.1 + y.2),
    Nat.cast_sum, sum_upper_triangle]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hpow : (PowerSeries.X : ℤ⟦X⟧) * PowerSeries.X ^ (a + b) * F =
      PowerSeries.X ^ (1 + a + b) * F := by ring
  rw [hpow, PowerSeries.coeff_X_pow_mul', hF]; split_ifs <;> simp

/-- Exact formal power series coefficient interpretation of
$X \binom{2L - 2}{2}_X (-X^3; X)_{2L - 4} \in \mathbb{Z}[\![X]\!]$ at degree `w` as
`#(hookTripleWeightSet L w)` for every integer `L ≥ 2`. -/
theorem coeff_rhs_e2_eq_card_hookTripleWeightSet {L : ℕ} (hL : 2 ≤ L) (w : ℕ) :
    PowerSeries.coeff w
        ((PowerSeries.X : ℤ⟦X⟧) * QAnalogue.qBinom PowerSeries.X (2 * L - 2) 2 *
          QAnalogue.qPochhammer (-PowerSeries.X ^ 3) PowerSeries.X (2 * L - 4)) =
      (#(hookTripleWeightSet L w) : ℤ) := by
  have h := coeff_tripleWeightSetAux (M := 2 * L - 2) (B := 2 * L - 3) (by omega) w
  rwa [show 2 * L - 3 + 1 = 2 * L - 2 by omega, show (2 * L - 2) - 2 = 2 * L - 4 by omega] at h

private theorem coeff_oddWeightSetAux (K I D w : ℕ) :
    PowerSeries.coeff w
        (Ring.inverse (QAnalogue.qPochhammer (PowerSeries.X : ℤ⟦X⟧) (PowerSeries.X ^ 2) K) *
          (QAnalogue.qInt (PowerSeries.X ^ 2) I +
            PowerSeries.X ^ 3 * QAnalogue.qBinom (PowerSeries.X ^ 2) (D + 1) 2)) =
      (#(oddWeightSetAux K I D w) : ℤ) := by
  set G : ℤ⟦X⟧ := Ring.inverse (QAnalogue.qPochhammer PowerSeries.X (PowerSeries.X ^ 2) K)
  have hG : ∀ m, PowerSeries.coeff m G = (#(boundedOdds K m) : ℤ) :=
    coeff_ringInverse_qPochhammer_odd_eq_card_boundedOdds K
  rw [oddWeightSetAux, Finset.card_disjSum, Nat.cast_add, mul_add, map_add]; congr 1
  · rw [QAnalogue.qInt_def, Finset.mul_sum, map_sum, oddLeftSetAux,
      card_sigma_product_filter (α := ℕ), Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← pow_mul, PowerSeries.coeff_mul_X_pow', hG]; split_ifs <;> simp
  · have hflt : oddRightSetAux K D w =
        (((Finset.range (w + 1)).sigma (boundedOdds K)) ×ˢ
          ((Finset.range D ×ˢ Finset.range D).filter fun y ↦ y.1 ≤ y.2)).filter
          fun y ↦ y.1.1 + (3 + 2 * y.2.1 + 2 * y.2.2) = w := by
      ext y; simp only [oddRightSetAux, Finset.mem_filter, Finset.mem_product]
      exact ⟨fun ⟨⟨hs, hy⟩, hcd, hw⟩ ↦ ⟨⟨hs, hy, hcd⟩, by omega⟩,
        fun ⟨⟨hs, hy, hcd⟩, hw⟩ ↦ ⟨⟨hs, hy⟩, hcd, by omega⟩⟩
    rw [QAnalogue.qBinom_two_right_eq_sum, Nat.add_sub_cancel, Finset.mul_sum, Finset.mul_sum,
      map_sum, hflt,
      card_sigma_product_filter w (boundedOdds K) _ (fun y : ℕ × ℕ ↦ 3 + 2 * y.1 + 2 * y.2),
      Nat.cast_sum, sum_upper_triangle]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hpow : G * ((PowerSeries.X : ℤ⟦X⟧) ^ 3 * (PowerSeries.X ^ 2) ^ (c + d)) =
        G * PowerSeries.X ^ (3 + 2 * c + 2 * d) := by ring
    rw [hpow, PowerSeries.coeff_mul_X_pow', hG]; split_ifs <;> simp

/-- Exact formal power series coefficient interpretation of
$(X; X^2)_{L - 1}^{-1} ([L - 1]_{X^2} + X^3 \binom{L - 1}{2}_{X^2}) \in \mathbb{Z}[\![X]\!]$ at
degree `w` as `#(oddParamWeightSet L w)` for every integer `L ≥ 2`. -/
theorem coeff_lhs_e2_eq_card_oddParamWeightSet {L : ℕ} (hL : 2 ≤ L) (w : ℕ) :
    PowerSeries.coeff w
        (Ring.inverse (QAnalogue.qPochhammer (PowerSeries.X : ℤ⟦X⟧) (PowerSeries.X ^ 2) (L - 1)) *
          (QAnalogue.qInt (PowerSeries.X ^ 2) (L - 1) +
            PowerSeries.X ^ 3 * QAnalogue.qBinom (PowerSeries.X ^ 2) (L - 1) 2)) =
      (#(oddParamWeightSet L w) : ℤ) := by
  have h := coeff_oddWeightSetAux (L - 1) (L - 1) (L - 2) w
  rwa [show L - 2 + 1 = L - 1 by omega] at h

/-! ### Section 2: Parity Decomposition and Glaisher Injection `φ` -/

/-- Existence and uniqueness of the parity decomposition $a = 2c + 1 + f$, $b = 2d + 1 + f + e$
with $e, f \in \{0, 1\}$ and $0 \le c \le d \le L - 3$ for integers $1 \le a \le b \le 2L - 4$. -/
theorem existsUnique_parity_decomp {L a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * L - 4) :
    ∃! p : ℕ × ℕ × ℕ × ℕ, p.2.2.1 ≤ 1 ∧ p.2.2.2 ≤ 1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ L - 3 ∧
      a = 2 * p.1 + 1 + p.2.2.2 ∧ b = 2 * p.2.1 + 1 + p.2.2.2 + p.2.2.1 := by
  refine ⟨((a - 1) / 2, (a - 1) / 2 + (b - a) / 2, (b - a) % 2, (a - 1) % 2), ?_, ?_⟩
  · dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨c, d, e, f⟩ ⟨he, hf, _, _, ha_eq, hb_eq⟩
    dsimp only at he hf ha_eq hb_eq; ext <;> dsimp only <;> omega

private theorem smallParts_pos (e f : ℕ) :
    ∀ x ∈ Multiset.replicate e 1 + Multiset.replicate f 2, 0 < x := fun x hx ↦ by
  rw [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_replicate] at hx
  rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega

private theorem smallParts_nodup {e f : ℕ} (he : e ≤ 1) (hf : f ≤ 1) :
    (Multiset.replicate e 1 + Multiset.replicate f 2).Nodup := by
  rw [Multiset.nodup_iff_count_le_one]; intro x
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]; split_ifs <;> omega

private def phiCore : (Σ m : ℕ, m.Partition) × ℕ × ℕ →
    ((Σ m : ℕ, m.Partition) × ℕ) ⊕ ((Σ m : ℕ, m.Partition) × ℕ × ℕ)
  | (⟨m, μ⟩, a, b) =>
    if a = 0 then
      if b % 2 = 0 then
        Sum.inl (⟨m + 1, glaisherToOdds (μ.adjoinPartsOfEq
          (Multiset.replicate 1 1 + Multiset.replicate 0 2) (smallParts_pos 1 0) (by simp))⟩,
          b / 2)
      else
        Sum.inl (⟨m + 2, glaisherToOdds (μ.adjoinPartsOfEq
          (Multiset.replicate 0 1 + Multiset.replicate 1 2) (smallParts_pos 0 1) (by simp))⟩,
          b / 2)
    else
      let c := (a - 1) / 2; let f := (a - 1) % 2
      let e := (b - a) % 2; let d := c + (b - a) / 2
      Sum.inr (⟨m + e + 2 * f, glaisherToOdds (μ.adjoinPartsOfEq
        (Multiset.replicate e 1 + Multiset.replicate f 2)
        (smallParts_pos e f) (by simp [mul_comm]; omega))⟩, c, d)

/-- Explicit weight-preserving injection $\varphi : \mathcal{T} \to \mathcal{U}$ from
`hookTripleWeightSet L w` into `oddParamWeightSet L w` built from Glaisher's bijection by adjoining
at most one `1` and at most one `2` to `μ`. -/
def phiInjection (L w : ℕ) (t : (Σ m : ℕ, m.Partition) × ℕ × ℕ) :
    ((Σ m : ℕ, m.Partition) × ℕ) ⊕ ((Σ m : ℕ, m.Partition) × ℕ × ℕ) :=
  if t ∈ hookTripleWeightSet L w then phiCore t else Sum.inl (⟨0, default⟩, 0)

/-- Definitional formula for `Nat.Partition.phiInjection`. -/
theorem phiInjection_def (L w m : ℕ) (μ : m.Partition) (a b : ℕ) :
    phiInjection L w (⟨m, μ⟩, a, b) =
      if (⟨m, μ⟩, a, b) ∈ hookTripleWeightSet L w then
        if a = 0 then
          if b % 2 = 0 then
            Sum.inl (⟨m + 1, glaisherToOdds (μ.adjoinPartsOfEq
              (Multiset.replicate 1 1 + Multiset.replicate 0 2)
              (fun _ h ↦ by simp at h; omega) (by simp))⟩, b / 2)
          else
            Sum.inl (⟨m + 2, glaisherToOdds (μ.adjoinPartsOfEq
              (Multiset.replicate 0 1 + Multiset.replicate 1 2)
              (fun _ h ↦ by simp at h; omega) (by simp))⟩, b / 2)
        else
          let c := (a - 1) / 2; let f := (a - 1) % 2
          let e := (b - a) % 2; let d := c + (b - a) / 2
          Sum.inr (⟨m + e + 2 * f, glaisherToOdds (μ.adjoinPartsOfEq
            (Multiset.replicate e 1 + Multiset.replicate f 2)
            (fun _ h ↦ by
              rw [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_replicate] at h
              rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega)
            (by simp [mul_comm]; omega))⟩, c, d)
      else Sum.inl (⟨0, default⟩, 0) := by rfl

private theorem adjoin_smallParts_mem_distincts {m n e f : ℕ} {μ : m.Partition}
    (hμ_dist : μ ∈ distincts m) (hμ3 : ∀ x ∈ μ.parts, 3 ≤ x) (he : e ≤ 1) (hf : f ≤ 1)
    (hn : m + (Multiset.replicate e 1 + Multiset.replicate f 2).sum = n) :
    μ.adjoinPartsOfEq (Multiset.replicate e 1 + Multiset.replicate f 2)
      (smallParts_pos e f) hn ∈ distincts n := by
  rw [mem_distincts_iff_nodup, adjoinPartsOfEq_parts, Multiset.nodup_add]
  refine ⟨mem_distincts_iff_nodup.mp hμ_dist, smallParts_nodup he hf,
    Multiset.disjoint_left.mpr fun {x} hxμ hxs ↦ ?_⟩
  have := hμ3 x hxμ
  rw [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_replicate] at hxs
  rcases hxs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega

private theorem glaisher_adjoin_smallParts_mem_boundedOdds {L m n e f : ℕ} (hL : 2 ≤ L)
    {μ : m.Partition} (hμ : μ ∈ distinctThreeBound (2 * L - 2) m)
    (hn : m + (Multiset.replicate e 1 + Multiset.replicate f 2).sum = n) :
    glaisherToOdds (μ.adjoinPartsOfEq (Multiset.replicate e 1 + Multiset.replicate f 2)
      (smallParts_pos e f) hn) ∈ boundedOdds (L - 1) n := by
  refine glaisherToOdds_mem_boundedOdds fun x hx ↦ ?_
  rw [adjoinPartsOfEq_parts, Multiset.mem_add] at hx
  rcases hx with hxμ | hxs
  · have := ((mem_distinctThreeBound.mp hμ).2 x hxμ).2; omega
  · rw [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_replicate] at hxs
    rcases hxs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega

/-- For `L ≥ 2`, `phiInjection L w` maps `hookTripleWeightSet L w` into `oddParamWeightSet L w`. -/
theorem phiInjection_mapsTo {L : ℕ} (hL : 2 ≤ L) (w : ℕ) :
    Set.MapsTo (phiInjection L w) (hookTripleWeightSet L w) (oddParamWeightSet L w) := by
  rintro ⟨⟨m, μ⟩, a, b⟩ ht
  rw [Finset.mem_coe] at ht ⊢
  simp only [phiInjection, ht, ↓reduceIte, phiCore]
  obtain ⟨hμ, hab, hb, hw⟩ := mem_hookTripleWeightSet.mp ht
  dsimp only at hμ hab hb hw
  split_ifs with ha0 hb_even <;> rw [mem_oddParamWeightSet] <;> dsimp only
  · exact ⟨glaisher_adjoin_smallParts_mem_boundedOdds hL hμ _, by omega, by omega⟩
  · exact ⟨glaisher_adjoin_smallParts_mem_boundedOdds hL hμ _, by omega, by omega⟩
  · exact ⟨glaisher_adjoin_smallParts_mem_boundedOdds hL hμ _, by omega, by omega, by omega⟩

private theorem phiCore_inj_of_three_le {M : ℕ}
    {t₁ t₂ : (Σ m : ℕ, m.Partition) × ℕ × ℕ}
    (h₁ : t₁.1.2 ∈ distinctThreeBound M t₁.1.1 ∧ t₁.2.1 ≤ t₁.2.2)
    (h₂ : t₂.1.2 ∈ distinctThreeBound M t₂.1.1 ∧ t₂.2.1 ≤ t₂.2.2)
    (heq : phiCore t₁ = phiCore t₂) : t₁ = t₂ := by
  rcases t₁ with ⟨⟨m₁, μ₁⟩, a₁, b₁⟩; rcases t₂ with ⟨⟨m₂, μ₂⟩, a₂, b₂⟩
  obtain ⟨hd₁, hbd₁⟩ := mem_distinctThreeBound.mp h₁.1
  obtain ⟨hd₂, hbd₂⟩ := mem_distinctThreeBound.mp h₂.1
  have hab₁ : a₁ ≤ b₁ := h₁.2; have hab₂ : a₂ ≤ b₂ := h₂.2
  dsimp only at hd₁ hbd₁ hd₂ hbd₂
  have h3₁ : ∀ x ∈ μ₁.parts, 3 ≤ x := fun x hx ↦ (hbd₁ x hx).1
  have h3₂ : ∀ x ∈ μ₂.parts, 3 ≤ x := fun x hx ↦ (hbd₂ x hx).1
  have hc₀ : ∀ {n : ℕ} (μ : n.Partition), (∀ x ∈ μ.parts, 3 ≤ x) →
      μ.parts.count 1 = 0 ∧ μ.parts.count 2 = 0 := fun μ h3 ↦
    ⟨Multiset.count_eq_zero.mpr fun h ↦ by have := h3 1 h; omega,
      Multiset.count_eq_zero.mpr fun h ↦ by have := h3 2 h; omega⟩
  obtain ⟨hc1₁, hc2₁⟩ := hc₀ μ₁ h3₁; obtain ⟨hc1₂, hc2₂⟩ := hc₀ μ₂ h3₂
  have hfinish : ∀ {e₁ f₁ e₂ f₂ n₁ n₂ : ℕ} (he₁ : e₁ ≤ 1) (hf₁ : f₁ ≤ 1)
      (he₂ : e₂ ≤ 1) (hf₂ : f₂ ≤ 1)
      (hn₁ : m₁ + (Multiset.replicate e₁ 1 + Multiset.replicate f₁ 2).sum = n₁)
      (hn₂ : m₂ + (Multiset.replicate e₂ 1 + Multiset.replicate f₂ 2).sum = n₂),
      (⟨n₁, glaisherToOdds (μ₁.adjoinPartsOfEq
        (Multiset.replicate e₁ 1 + Multiset.replicate f₁ 2) (smallParts_pos e₁ f₁) hn₁)⟩ :
        Σ n : ℕ, n.Partition) =
      ⟨n₂, glaisherToOdds (μ₂.adjoinPartsOfEq
        (Multiset.replicate e₂ 1 + Multiset.replicate f₂ 2) (smallParts_pos e₂ f₂) hn₂)⟩ →
      e₁ = e₂ ∧ f₁ = f₂ ∧ (⟨m₁, μ₁⟩ : Σ m : ℕ, m.Partition) = ⟨m₂, μ₂⟩ := by
    intro e₁ f₁ e₂ f₂ n₁ n₂ he₁ hf₁ he₂ hf₂ hn₁ hn₂ hsig
    have hparts := glaisherToOdds_parts_injective
      (adjoin_smallParts_mem_distincts hd₁ h3₁ he₁ hf₁ hn₁)
      (adjoin_smallParts_mem_distincts hd₂ h3₂ he₂ hf₂ hn₂)
      (congrArg (fun s : Σ n : ℕ, n.Partition ↦ s.2.parts) hsig)
    rw [adjoinPartsOfEq_parts, adjoinPartsOfEq_parts] at hparts
    have he_eq : e₁ = e₂ := by
      simpa [Multiset.count_replicate, hc1₁, hc1₂] using congrArg (·.count 1) hparts
    have hf_eq : f₁ = f₂ := by
      simpa [Multiset.count_replicate, hc2₁, hc2₂] using congrArg (·.count 2) hparts
    subst he_eq; subst hf_eq
    have hμ_parts : μ₁.parts = μ₂.parts := add_right_cancel hparts
    have hm_eq : m₁ = m₂ := by rw [← μ₁.parts_sum, ← μ₂.parts_sum, hμ_parts]
    subst hm_eq; exact ⟨rfl, rfl, Sigma.ext rfl (heq_of_eq (Nat.Partition.ext hμ_parts))⟩
  simp only [phiCore] at heq
  by_cases ha₁ : a₁ = 0 <;> by_cases ha₂ : a₂ = 0
  · subst ha₁; subst ha₂; simp only [↓reduceIte] at heq
    by_cases hb₁ : b₁ % 2 = 0 <;> by_cases hb₂ : b₂ % 2 = 0 <;>
      simp only [hb₁, hb₂, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq] at heq
    · obtain ⟨_, _, hsig⟩ := hfinish le_rfl (Nat.zero_le 1) le_rfl (Nat.zero_le 1) _ _ heq.1
      have := heq.2; exact congrArg₂ Prod.mk hsig (congrArg₂ Prod.mk rfl (by omega))
    · obtain ⟨h, _, _⟩ := hfinish le_rfl (Nat.zero_le 1) (Nat.zero_le 1) le_rfl _ _ heq.1; omega
    · obtain ⟨h, _, _⟩ := hfinish (Nat.zero_le 1) le_rfl le_rfl (Nat.zero_le 1) _ _ heq.1; omega
    · obtain ⟨_, _, hsig⟩ := hfinish (Nat.zero_le 1) le_rfl (Nat.zero_le 1) le_rfl _ _ heq.1
      have := heq.2; exact congrArg₂ Prod.mk hsig (congrArg₂ Prod.mk rfl (by omega))
  · simp only [ha₁, ha₂, ↓reduceIte] at heq; split_ifs at heq
  · simp only [ha₁, ha₂, ↓reduceIte] at heq; split_ifs at heq
  · simp only [ha₁, ha₂, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at heq
    obtain ⟨hsig_eq, hc_eq, hd_eq⟩ := heq
    obtain ⟨he_eq, hf_eq, hsig⟩ := hfinish (by omega) (by omega) (by omega) (by omega) _ _ hsig_eq
    exact congrArg₂ Prod.mk hsig (congrArg₂ Prod.mk (by omega) (by omega))

/-- `phiInjection L w` is injective on `hookTripleWeightSet L w`. -/
theorem phiInjection_injOn (L w : ℕ) : Set.InjOn (phiInjection L w) (hookTripleWeightSet L w) := by
  intro t₁ ht₁ t₂ ht₂ heq; rw [Finset.mem_coe] at ht₁ ht₂
  simp only [phiInjection, ht₁, ht₂, ↓reduceIte] at heq
  exact phiCore_inj_of_three_le ⟨(mem_hookTripleWeightSet.mp ht₁).1,
      (mem_hookTripleWeightSet.mp ht₁).2.1⟩
    ⟨(mem_hookTripleWeightSet.mp ht₂).1, (mem_hookTripleWeightSet.mp ht₂).2.1⟩ heq
/-- For `L ≥ 2` and every weight `w`, `#(hookTripleWeightSet L w) ≤ #(oddParamWeightSet L w)`. -/
theorem card_hookTripleWeightSet_le_card_oddParamWeightSet {L : ℕ} (hL : 2 ≤ L) (w : ℕ) :
    #(hookTripleWeightSet L w) ≤ #(oddParamWeightSet L w) :=
  Finset.card_le_card_of_injOn (phiInjection L w)
    (phiInjection_mapsTo hL w) (phiInjection_injOn L w)
/-- Combinatorial proof in `ℤ⟦X⟧` of the strengthened coefficientwise $q$-series inequality for
every integer `L ≥ 2` via `phiInjection`. -/
theorem qSeries_hookTwo_strengthened_int_combinatorial {L : ℕ} (hL : 2 ≤ L) :
    PowerSeries.CoeffLe
      ((PowerSeries.X : ℤ⟦X⟧) * QAnalogue.qBinom PowerSeries.X (2 * L - 2) 2 *
        QAnalogue.qPochhammer (-PowerSeries.X ^ 3) PowerSeries.X (2 * L - 4))
      (Ring.inverse (QAnalogue.qPochhammer (PowerSeries.X : ℤ⟦X⟧) (PowerSeries.X ^ 2) (L - 1)) *
        (QAnalogue.qInt (PowerSeries.X ^ 2) (L - 1) +
          PowerSeries.X ^ 3 * QAnalogue.qBinom (PowerSeries.X ^ 2) (L - 1) 2)) := by
  rw [PowerSeries.coeffLe_iff]; intro w
  rw [coeff_rhs_e2_eq_card_hookTripleWeightSet hL w, coeff_lhs_e2_eq_card_oddParamWeightSet hL w]
  exact Nat.cast_le.mpr (card_hookTripleWeightSet_le_card_oddParamWeightSet hL w)

/-- Combinatorial proof in `ℤ⟦X⟧` of the Berkovich–Dhar coefficientwise conjecture for every
integer `L ≥ 4` by restricting `phiInjection (L - 1) w`. -/
theorem berkovich_dhar_coeff_conjecture_int_combinatorial {L : ℕ} (hL : 4 ≤ L) :
    PowerSeries.CoeffLe
      ((PowerSeries.X : ℤ⟦X⟧) * QAnalogue.qBinom PowerSeries.X (L - 2) 2 *
        QAnalogue.qPochhammer (-PowerSeries.X ^ 3) PowerSeries.X (L - 4))
      (Ring.inverse (QAnalogue.qPochhammer (PowerSeries.X : ℤ⟦X⟧) (PowerSeries.X ^ 2) L) *
        (QAnalogue.qInt (PowerSeries.X ^ 2) (L - 1) +
          PowerSeries.X ^ 3 * QAnalogue.qBinom (PowerSeries.X ^ 2) (L - 2) 2)) := by
  rw [PowerSeries.coeffLe_iff]; intro w
  have hrhs : PowerSeries.coeff w
      ((PowerSeries.X : ℤ⟦X⟧) * QAnalogue.qBinom PowerSeries.X (L - 2) 2 *
        QAnalogue.qPochhammer (-PowerSeries.X ^ 3) PowerSeries.X (L - 4)) =
      (#(tripleWeightSetAux (L - 2) (L - 3) w) : ℤ) := by
    have h := coeff_tripleWeightSetAux (M := L - 2) (B := L - 3) (by omega) w
    rwa [show L - 3 + 1 = L - 2 by omega, show (L - 2) - 2 = L - 4 by omega] at h
  have hlhs : PowerSeries.coeff w
      (Ring.inverse (QAnalogue.qPochhammer (PowerSeries.X : ℤ⟦X⟧) (PowerSeries.X ^ 2) L) *
        (QAnalogue.qInt (PowerSeries.X ^ 2) (L - 1) +
          PowerSeries.X ^ 3 * QAnalogue.qBinom (PowerSeries.X ^ 2) (L - 2) 2)) =
      (#(oddWeightSetAux L (L - 1) (L - 3) w) : ℤ) := by
    have h := coeff_oddWeightSetAux L (L - 1) (L - 3) w
    rwa [show L - 3 + 1 = L - 2 by omega] at h
  rw [hrhs, hlhs]
  have hsub_dom : tripleWeightSetAux (L - 2) (L - 3) w ⊆ hookTripleWeightSet (L - 1) w := by
    intro t ht; obtain ⟨hμ, hab, hb, hw⟩ := mem_tripleWeightSetAux.mp ht
    exact mem_hookTripleWeightSet.mpr ⟨distinctThreeBound_mono (by omega) _ hμ, hab, by omega, hw⟩
  have hsub_cod : oddParamWeightSet (L - 1) w ⊆ oddWeightSetAux L (L - 1) (L - 3) w := by
    intro z hz; rw [mem_oddParamWeightSet] at hz; rw [mem_oddWeightSetAux]
    cases z with
    | inl x => exact ⟨boundedOdds_mono (by omega) _ hz.1, by omega, hz.2.2⟩
    | inr y => exact ⟨boundedOdds_mono (by omega) _ hz.1, hz.2.1, by omega, hz.2.2.2⟩
  refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (phiInjection (L - 1) w) ?_ ?_)
  · exact fun t ht ↦ hsub_cod (phiInjection_mapsTo (by omega : 2 ≤ L - 1) w (hsub_dom ht))
  · exact (phiInjection_injOn (L - 1) w).mono (Finset.coe_subset.mpr hsub_dom)

/-! ### Section 3: Explicit Injections `α : 𝒟 → 𝒯` and `ψ : 𝒰 → 𝒪` -/

private def alphaRowMin (S : Finset (ℕ × ℕ)) : ℕ :=
  if h : (S.image Prod.fst).Nonempty then (S.image Prod.fst).min' h else 0
private def alphaRowMax (S : Finset (ℕ × ℕ)) : ℕ :=
  if h : (S.image Prod.fst).Nonempty then (S.image Prod.fst).max' h else 0
private def alphaDelta {n : ℕ} (p : n.Partition) (i₀ j₀ k : ℕ) : ℕ :=
  if k ≤ i₀ then (YoungDiagram.ofPartition p).rowLen k - 2
  else if k ≤ j₀ then (YoungDiagram.ofPartition p).rowLen k - 1
  else (YoungDiagram.ofPartition p).rowLen k

private def alphaShift (a b d : ℕ) : ℕ :=
  if b + 3 ≤ d then d else if a + 2 ≤ d then d + 1 else d + 2
private def alphaUnshift (a b m : ℕ) : ℕ :=
  if b + 3 ≤ m then m else if a + 3 ≤ m then m - 1 else m - 2
private theorem alphaShift_pos (a b d : ℕ) : 0 < alphaShift a b d := by
  simp only [alphaShift]; split_ifs <;> omega

private def finsetToPartition (M : Finset ℕ) (hpos : ∀ y ∈ M, 0 < y) :
    (∑ y ∈ M, y).Partition :=
  ⟨M.val, fun hy ↦ hpos _ (Finset.mem_def.mpr hy),
    by rw [← Multiset.map_id M.val, ← Finset.sum_eq_multiset_sum]; rfl⟩

private def alphaCore {n : ℕ} (x : n.Partition × Finset (ℕ × ℕ)) :
    (Σ m : ℕ, m.Partition) × ℕ × ℕ :=
  let r := (YoungDiagram.ofPartition x.1).colLen 0
  let i₀ := alphaRowMin x.2; let j₀ := alphaRowMax x.2
  let D := (Finset.range r).image (alphaDelta x.1 i₀ j₀)
  let a := alphaDelta x.1 i₀ j₀ (r - 1 - i₀) - 1
  let b := alphaDelta x.1 i₀ j₀ (r - 1 - j₀) - 2
  let M := ((D.erase (a + 1)).erase (b + 2)).image (alphaShift a b)
  (⟨∑ y ∈ M, y, finsetToPartition M fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨d, _, rfl⟩; exact alphaShift_pos a b d⟩, a, b)

/-- Explicit injection $\alpha : \mathcal{D} \to \mathcal{T}$ from
`distinctHookTwoPairs (2 * L) n` into `hookTripleWeightSet L (n - 5)`, encoding the two marked
hook-length-two rows via the strictly decreasing sequence $\delta$ and its shifted complement
$\mu$. -/
def alphaInjection (L n : ℕ) (x : n.Partition × Finset (ℕ × ℕ)) :
    (Σ m : ℕ, m.Partition) × ℕ × ℕ :=
  if x ∈ distinctHookTwoPairs (2 * L) n then alphaCore x else (⟨0, default⟩, 0, 0)

/-- Definitional formula for `Nat.Partition.alphaInjection`. -/
theorem alphaInjection_def (L n : ℕ) (x : n.Partition × Finset (ℕ × ℕ)) :
    alphaInjection L n x =
      if x ∈ distinctHookTwoPairs (2 * L) n then
        let r := (YoungDiagram.ofPartition x.1).colLen 0
        let i₀ := if h : (x.2.image Prod.fst).Nonempty then (x.2.image Prod.fst).min' h else 0
        let j₀ := if h : (x.2.image Prod.fst).Nonempty then (x.2.image Prod.fst).max' h else 0
        let δ := fun k ↦ if k ≤ i₀ then (YoungDiagram.ofPartition x.1).rowLen k - 2
          else if k ≤ j₀ then (YoungDiagram.ofPartition x.1).rowLen k - 1
          else (YoungDiagram.ofPartition x.1).rowLen k
        let D := (Finset.range r).image δ
        let a := δ (r - 1 - i₀) - 1; let b := δ (r - 1 - j₀) - 2
        let M := ((D.erase (a + 1)).erase (b + 2)).image
          fun d ↦ if b + 3 ≤ d then d else if a + 2 ≤ d then d + 1 else d + 2
        (⟨∑ y ∈ M, y, ⟨M.val, fun hy ↦ by
            rcases Finset.mem_image.mp (Finset.mem_def.mpr hy) with ⟨_, _, rfl⟩
            split_ifs <;> omega,
          by rw [← Multiset.map_id M.val, ← Finset.sum_eq_multiset_sum]; rfl⟩⟩, a, b)
      else (⟨0, default⟩, 0, 0) := by rfl

private theorem injOn_range_of_strictAnti {r : ℕ} {δ : ℕ → ℕ}
    (hanti : ∀ k₁ k₂ : ℕ, k₁ < k₂ → k₂ < r → δ k₂ < δ k₁) :
    Set.InjOn δ (↑(Finset.range r) : Set ℕ) := by
  intro u hu v hv heq; rw [Finset.mem_coe, Finset.mem_range] at hu hv
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · exact absurd heq (hanti u v hlt hv).ne'
  · rfl
  · exact absurd heq (hanti v u hgt hu).ne

private theorem rowMin_rowMax_of_pair {S : Finset (ℕ × ℕ)} {u v : ℕ} (huv : u < v)
    (himg : S.image Prod.fst = {u, v}) :
    alphaRowMin S = u ∧ alphaRowMax S = v := by
  have hne : (S.image Prod.fst).Nonempty := by rw [himg]; simp
  simp only [alphaRowMin, alphaRowMax, hne, ↓reduceDIte]
  refine ⟨le_antisymm (Finset.min'_le _ u (by rw [himg]; simp))
      (Finset.le_min' _ _ _ fun k hk ↦ ?_),
    le_antisymm (Finset.max'_le _ _ _ fun k hk ↦ ?_)
      (Finset.le_max' _ v (by rw [himg]; simp))⟩
  all_goals
    rw [himg, Finset.mem_insert, Finset.mem_singleton] at hk; rcases hk with rfl | rfl <;> omega

private theorem distinctHookTwoPairs_row_structure {M n : ℕ} {p : n.Partition}
    {S : Finset (ℕ × ℕ)} (hx : (p, S) ∈ distinctHookTwoPairs M n) :
    p ∈ distincts n ∧
      (∀ k, (YoungDiagram.ofPartition p).rowLen k ≤ M) ∧
      alphaRowMin S < alphaRowMax S ∧
      alphaRowMax S < (YoungDiagram.ofPartition p).colLen 0 ∧
      2 ≤ (YoungDiagram.ofPartition p).rowLen (alphaRowMin S) -
        (YoungDiagram.ofPartition p).rowLen (alphaRowMin S + 1) ∧
      2 ≤ (YoungDiagram.ofPartition p).rowLen (alphaRowMax S) -
        (YoungDiagram.ofPartition p).rowLen (alphaRowMax S + 1) ∧
      S = {(alphaRowMin S, (YoungDiagram.ofPartition p).rowLen (alphaRowMin S) - 2),
        (alphaRowMax S, (YoungDiagram.ofPartition p).rowLen (alphaRowMax S) - 2)} := by
  obtain ⟨hp_bd, hS_pow⟩ := mem_distinctHookTwoPairs.mp hx
  dsimp only at hp_bd hS_pow
  obtain ⟨hp_dist, hp_largest⟩ := mem_boundedDistincts_iff_largestPart_le.mp hp_bd
  obtain ⟨hS_sub, hS_card⟩ := Finset.mem_powersetCard.mp hS_pow
  have hrow_le : ∀ k, (YoungDiagram.ofPartition p).rowLen k ≤ M := fun k ↦
    ((YoungDiagram.ofPartition p).rowLen_anti 0 k k.zero_le).trans
      ((largestPart_eq_rowLen_zero p).symm.trans_le hp_largest)
  have hinj_fst : Set.InjOn Prod.fst (↑S : Set (ℕ × ℕ)) := fun c₁ hc₁ c₂ hc₂ hfst ↦ by
    have hs₁ := ((mem_hookCells_two_iff_of_mem_distincts hp_dist).mp (hS_sub hc₁)).2
    have hs₂ := ((mem_hookCells_two_iff_of_mem_distincts hp_dist).mp (hS_sub hc₂)).2
    exact Prod.ext hfst (by rw [hs₁, hs₂, hfst])
  obtain ⟨u, v, huv_ne, himg⟩ := Finset.card_eq_two.mp
    ((Finset.card_image_of_injOn hinj_fst).trans hS_card)
  suffices hord : ∀ a b : ℕ, a < b → S.image Prod.fst = {a, b} →
      alphaRowMin S < alphaRowMax S ∧
        alphaRowMax S < (YoungDiagram.ofPartition p).colLen 0 ∧
        2 ≤ (YoungDiagram.ofPartition p).rowLen (alphaRowMin S) -
          (YoungDiagram.ofPartition p).rowLen (alphaRowMin S + 1) ∧
        2 ≤ (YoungDiagram.ofPartition p).rowLen (alphaRowMax S) -
          (YoungDiagram.ofPartition p).rowLen (alphaRowMax S + 1) ∧
        S = {(alphaRowMin S, (YoungDiagram.ofPartition p).rowLen (alphaRowMin S) - 2),
          (alphaRowMax S, (YoungDiagram.ofPartition p).rowLen (alphaRowMax S) - 2)} by
    rcases lt_or_gt_of_ne huv_ne with hab | hba
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hord u v hab himg; exact ⟨hp_dist, hrow_le, h1, h2, h3, h4, h5⟩
    · rw [Finset.pair_comm] at himg
      obtain ⟨h1, h2, h3, h4, h5⟩ := hord v u hba himg; exact ⟨hp_dist, hrow_le, h1, h2, h3, h4, h5⟩
  intro a b hab hab_img
  obtain ⟨hmin, hmax⟩ := rowMin_rowMax_of_pair hab hab_img
  rw [hmin, hmax]
  obtain ⟨⟨ca1, ca2⟩, hca_S, hca_fst⟩ :=
    Finset.mem_image.mp (by rw [hab_img]; simp : a ∈ S.image Prod.fst)
  obtain ⟨⟨cb1, cb2⟩, hcb_S, hcb_fst⟩ :=
    Finset.mem_image.mp (by rw [hab_img]; simp : b ∈ S.image Prod.fst)
  dsimp only at hca_fst hcb_fst; subst ca1; subst cb1
  obtain ⟨hgapa, hsnda⟩ := (mem_hookCells_two_iff_of_mem_distincts hp_dist).mp (hS_sub hca_S)
  obtain ⟨hgapb, hsndb⟩ := (mem_hookCells_two_iff_of_mem_distincts hp_dist).mp (hS_sub hcb_S)
  dsimp only at hgapa hsnda hgapb hsndb; subst ca2; subst cb2
  have hb_col : b < (YoungDiagram.ofPartition p).colLen 0 :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
  refine ⟨hab, hb_col, hgapa, hgapb, ?_⟩
  ext ⟨c1, c2⟩; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  refine ⟨fun hc ↦ ?_, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hca_S)
    (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hcb_S)⟩
  have hc_fst : c1 ∈ S.image Prod.fst := Finset.mem_image_of_mem Prod.fst hc
  rw [hab_img, Finset.mem_insert, Finset.mem_singleton] at hc_fst
  have hsnd := ((mem_hookCells_two_iff_of_mem_distincts hp_dist).mp (hS_sub hc)).2
  dsimp only at hsnd
  rcases hc_fst with rfl | rfl
  · exact Or.inl ⟨rfl, hsnd⟩
  · exact Or.inr ⟨rfl, hsnd⟩

private theorem alphaDelta_strictAnti {n : ℕ} {p : n.Partition} (hp : p ∈ distincts n)
    {i₀ j₀ : ℕ} (hij : i₀ < j₀)
    (hgi : 2 ≤ (YoungDiagram.ofPartition p).rowLen i₀ -
      (YoungDiagram.ofPartition p).rowLen (i₀ + 1))
    (hgj : 2 ≤ (YoungDiagram.ofPartition p).rowLen j₀ -
      (YoungDiagram.ofPartition p).rowLen (j₀ + 1))
    (k₁ k₂ : ℕ) (h12 : k₁ < k₂) (hk₂ : k₂ < (YoungDiagram.ofPartition p).colLen 0) :
    alphaDelta p i₀ j₀ k₂ < alphaDelta p i₀ j₀ k₁ := by
  have hstep : ∀ k, k + 1 < (YoungDiagram.ofPartition p).colLen 0 →
      alphaDelta p i₀ j₀ (k + 1) < alphaDelta p i₀ j₀ k := by
    intro k hk1
    have hlt := rowLen_succ_lt_of_mem_distincts hp (Nat.lt_of_succ_lt hk1)
    have hpos1 : 1 ≤ (YoungDiagram.ofPartition p).rowLen (k + 1) :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hk1)
    have hge_j : k + 1 ≤ j₀ → 2 ≤ (YoungDiagram.ofPartition p).rowLen (k + 1) := fun hkj ↦ by
      have := (YoungDiagram.ofPartition p).rowLen_anti (k + 1) j₀ hkj; omega
    simp only [alphaDelta]
    by_cases h1 : k + 1 ≤ i₀
    · have := hge_j (by omega); simp only [h1, show k ≤ i₀ by omega, ↓reduceIte]; omega
    · by_cases h2 : k ≤ i₀
      · have hk_eq : k = i₀ := by omega
        subst k; have := hge_j (by omega)
        simp only [h1, le_rfl, show i₀ + 1 ≤ j₀ by omega, ↓reduceIte]; omega
      · by_cases h3 : k + 1 ≤ j₀
        · have := hge_j h3; simp only [h1, h2, h3, show k ≤ j₀ by omega, ↓reduceIte]; omega
        · by_cases h4 : k ≤ j₀
          · have hk_eq : k = j₀ := by omega
            subst k; simp only [h1, h2, h3, le_rfl, ↓reduceIte]; omega
          · simp only [h1, h2, h3, h4, ↓reduceIte]; omega
  induction k₂ with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ h12) with rfl | hlt
    · exact hstep k₁ hk₂
    · exact (hstep m hk₂).trans (ih hlt (Nat.lt_of_succ_lt hk₂))

private theorem alphaDelta_bounds {M n : ℕ} {p : n.Partition}
    (hp : p ∈ distincts n) (hrow : ∀ k, (YoungDiagram.ofPartition p).rowLen k ≤ M)
    {i₀ j₀ : ℕ} (hij : i₀ < j₀) (hj : j₀ < (YoungDiagram.ofPartition p).colLen 0)
    (hgi : 2 ≤ (YoungDiagram.ofPartition p).rowLen i₀ -
      (YoungDiagram.ofPartition p).rowLen (i₀ + 1))
    (hgj : 2 ≤ (YoungDiagram.ofPartition p).rowLen j₀ -
      (YoungDiagram.ofPartition p).rowLen (j₀ + 1))
    {k : ℕ} (hk : k < (YoungDiagram.ofPartition p).colLen 0) :
    1 ≤ alphaDelta p i₀ j₀ k ∧ alphaDelta p i₀ j₀ k ≤ M - 2 := by
  have hanti := alphaDelta_strictAnti hp hij hgi hgj
  have h0_le : alphaDelta p i₀ j₀ k ≤ alphaDelta p i₀ j₀ 0 := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact le_rfl
    · exact (hanti 0 k hpos hk).le
  have h0_bound : alphaDelta p i₀ j₀ 0 ≤ M - 2 := by
    simp only [alphaDelta, Nat.zero_le, ↓reduceIte]; have := hrow 0; omega
  let last := (YoungDiagram.ofPartition p).colLen 0 - 1
  have hlast_pos : 1 ≤ alphaDelta p i₀ j₀ last := by
    have hlast_lt : last < (YoungDiagram.ofPartition p).colLen 0 := by omega
    have hpos_last : 1 ≤ (YoungDiagram.ofPartition p).rowLen last :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlast_lt)
    have hnot_i : ¬ last ≤ i₀ := by omega
    simp only [alphaDelta, hnot_i, ↓reduceIte]
    split_ifs with hlj
    · have hle_j : last = j₀ := by omega
      rw [hle_j]; omega
    · exact hpos_last
  have hlast_le : alphaDelta p i₀ j₀ last ≤ alphaDelta p i₀ j₀ k := by
    rcases eq_or_lt_of_le (by omega : k ≤ last) with rfl | hlt
    · exact le_rfl
    · exact (hanti k last hlt (by omega)).le
  exact ⟨hlast_pos.trans hlast_le, h0_le.trans h0_bound⟩

private theorem card_filter_lt_of_strictAnti {r : ℕ} {δ : ℕ → ℕ}
    (hanti : ∀ k₁ k₂ : ℕ, k₁ < k₂ → k₂ < r → δ k₂ < δ k₁) {k : ℕ} (hk : k < r) :
    #{d ∈ (Finset.range r).image δ | δ k < d} = k ∧
      #{d ∈ (Finset.range r).image δ | d < δ k} = r - 1 - k := by
  have hinj := injOn_range_of_strictAnti hanti
  have hgt_eq : {d ∈ (Finset.range r).image δ | δ k < d} = (Finset.range k).image δ := by
    ext d; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    refine ⟨?_, fun ⟨m, hm, hd⟩ ↦ ⟨⟨m, hm.trans hk, hd⟩, hd ▸ hanti m k hm hk⟩⟩
    rintro ⟨⟨m, hm, rfl⟩, hlt⟩; refine ⟨m, ?_, rfl⟩
    by_contra! hkm; rcases eq_or_lt_of_le hkm with rfl | hgt
    · exact (Nat.lt_irrefl _) hlt
    · exact (not_lt_of_gt (hanti k m hgt hm)) hlt
  have hlt_eq : {d ∈ (Finset.range r).image δ | d < δ k} = (Finset.Ico (k + 1) r).image δ := by
    ext d; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    refine ⟨?_, fun ⟨m, ⟨hkm, hmr⟩, hd⟩ ↦ ⟨⟨m, hmr, hd⟩, hd ▸ hanti k m hkm hmr⟩⟩
    rintro ⟨⟨m, hm, rfl⟩, hlt⟩; refine ⟨m, ⟨?_, hm⟩, rfl⟩
    by_contra! hmk; rcases eq_or_lt_of_le (Nat.le_of_lt_succ hmk) with rfl | hgt
    · exact (Nat.lt_irrefl _) hlt
    · exact (not_lt_of_gt (hanti m k hgt hk)) hlt
  rw [hgt_eq, hlt_eq,
    Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.range_mono hk.le))),
    Finset.card_image_of_injOn (hinj.mono fun m hm ↦ Finset.mem_coe.mpr
      (Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_coe.mp hm)).2)),
    Finset.card_range, Nat.card_Ico]
  omega

private theorem alphaUnshift_alphaShift {a b d : ℕ} (hab : a ≤ b) (hd1 : d ≠ a + 1)
    (hd2 : d ≠ b + 2) : alphaUnshift a b (alphaShift a b d) = d := by
  simp only [alphaShift, alphaUnshift]; split_ifs <;> omega

private theorem alphaCore_elem_props {M n : ℕ} {p : n.Partition} {S : Finset (ℕ × ℕ)}
    (hx : (p, S) ∈ distinctHookTwoPairs M n) :
    let r := (YoungDiagram.ofPartition p).colLen 0
    let i₀ := alphaRowMin S
    let j₀ := alphaRowMax S
    let D := (Finset.range r).image (alphaDelta p i₀ j₀)
    let a := (alphaCore (p, S)).2.1
    let b := (alphaCore (p, S)).2.2
    a + 1 < b + 2 ∧ b + 2 ≤ M - 2 ∧ a + 1 ∈ D ∧ b + 2 ∈ D ∧
      #{d ∈ D | d < a + 1} = i₀ ∧ #{d ∈ D | d < b + 2} = j₀ := by
  obtain ⟨hp_dist, hrow_le, hij, hj_col, hgi, hgj, _⟩ := distinctHookTwoPairs_row_structure hx
  have hanti := alphaDelta_strictAnti hp_dist hij hgi hgj
  let r := (YoungDiagram.ofPartition p).colLen 0
  let i₀ := alphaRowMin S
  let j₀ := alphaRowMax S
  have hka_lt : r - 1 - i₀ < r := by dsimp only [r, i₀, j₀]; omega
  have hkb_lt : r - 1 - j₀ < r := by dsimp only [r, i₀, j₀]; omega
  have hδ_lt : alphaDelta p i₀ j₀ (r - 1 - i₀) < alphaDelta p i₀ j₀ (r - 1 - j₀) :=
    hanti _ _ (by dsimp only [r, i₀, j₀]; omega) hka_lt
  have hδa := (alphaDelta_bounds hp_dist hrow_le hij hj_col hgi hgj hka_lt).1
  have hδb := alphaDelta_bounds hp_dist hrow_le hij hj_col hgi hgj hkb_lt
  have ha1 : (alphaCore (p, S)).2.1 + 1 = alphaDelta p i₀ j₀ (r - 1 - i₀) := by
    change alphaDelta p i₀ j₀ (r - 1 - i₀) - 1 + 1 = _; dsimp only [r, i₀, j₀] at *; omega
  have hb2 : (alphaCore (p, S)).2.2 + 2 = alphaDelta p i₀ j₀ (r - 1 - j₀) := by
    change alphaDelta p i₀ j₀ (r - 1 - j₀) - 2 + 2 = _; dsimp only [r, i₀, j₀] at *; omega
  refine ⟨by dsimp only [r, i₀, j₀] at *; omega, by dsimp only [r, i₀, j₀] at *; omega,
    Finset.mem_image.mpr ⟨r - 1 - i₀, Finset.mem_range.mpr hka_lt, ha1.symm⟩,
    Finset.mem_image.mpr ⟨r - 1 - j₀, Finset.mem_range.mpr hkb_lt, hb2.symm⟩, ?_, ?_⟩
  · rw [ha1, (card_filter_lt_of_strictAnti hanti hka_lt).2]; dsimp only [r, i₀, j₀]; omega
  · rw [hb2, (card_filter_lt_of_strictAnti hanti hkb_lt).2]; dsimp only [r, i₀, j₀]; omega

private theorem row_sum_alphaDelta {n : ℕ} {p : n.Partition} {S : Finset (ℕ × ℕ)}
    (hij : alphaRowMin S < alphaRowMax S)
    (hj_col : alphaRowMax S < (YoungDiagram.ofPartition p).colLen 0)
    (hgj : 2 ≤ (YoungDiagram.ofPartition p).rowLen (alphaRowMax S))
    (hinj : Set.InjOn (alphaDelta p (alphaRowMin S) (alphaRowMax S))
      (↑(Finset.range ((YoungDiagram.ofPartition p).colLen 0)) : Set ℕ)) :
    (∑ d ∈ (Finset.range ((YoungDiagram.ofPartition p).colLen 0)).image
        (alphaDelta p (alphaRowMin S) (alphaRowMax S)), d) +
      (alphaRowMin S + 1) + (alphaRowMax S + 1) = n := by
  let Y := YoungDiagram.ofPartition p; let r := Y.colLen 0
  let i₀ := alphaRowMin S; let j₀ := alphaRowMax S
  have hrow_sum : ∑ k ∈ Finset.range r, Y.rowLen k = n :=
    (Y.card_eq_sum_range_rowLen le_rfl).symm.trans (YoungDiagram.card_ofPartition p)
  have hpoint : ∀ k ∈ Finset.range r,
      alphaDelta p i₀ j₀ k + (if k ≤ i₀ then 1 else 0) + (if k ≤ j₀ then 1 else 0) =
        Y.rowLen k := fun k _ ↦ by
    have hge_j : k ≤ j₀ → 2 ≤ Y.rowLen k := fun hkj ↦ by
      have := Y.rowLen_anti k j₀ hkj; dsimp only [Y, j₀] at *; omega
    simp only [alphaDelta]; dsimp only [Y, i₀, j₀] at *
    by_cases h1 : k ≤ alphaRowMin S
    · have := hge_j (by omega); simp only [h1, show k ≤ alphaRowMax S by omega, ↓reduceIte]; omega
    · by_cases h2 : k ≤ alphaRowMax S
      · have := hge_j h2; simp only [h1, h2, ↓reduceIte]; omega
      · simp only [h1, h2, ↓reduceIte]; omega
  have hcard_le : ∀ m < r, (∑ k ∈ Finset.range r, if k ≤ m then 1 else 0) = m + 1 := fun m hm ↦ by
    rw [Finset.sum_boole, Nat.cast_id]
    have hflt : {k ∈ Finset.range r | k ≤ m} = Finset.range (m + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hflt, Finset.card_range]
  rw [Finset.sum_image hinj, ← hcard_le i₀ (hij.trans hj_col), ← hcard_le j₀ hj_col,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_congr rfl hpoint, hrow_sum]

/-- For `L ≥ 2` and `n ≥ 6`, `alphaInjection L n` maps `distinctHookTwoPairs (2 * L) n` into
`hookTripleWeightSet L (n - 5)`. -/
theorem alphaInjection_mapsTo {L n : ℕ} (hL : 2 ≤ L) (hn : 6 ≤ n) :
    Set.MapsTo (alphaInjection L n) (distinctHookTwoPairs (2 * L) n)
      (hookTripleWeightSet L (n - 5)) := by
  rintro ⟨p, S⟩ hx; rw [Finset.mem_coe] at hx ⊢; simp only [alphaInjection, hx, ↓reduceIte]
  obtain ⟨hp_dist, hrow_le, hij, hj_col, hgi, hgj, _⟩ := distinctHookTwoPairs_row_structure hx
  obtain ⟨hab_lt, hb2_le, ha1_mem, hb2_mem, hci, hcj⟩ := alphaCore_elem_props hx
  have hinj_δ := injOn_range_of_strictAnti (alphaDelta_strictAnti hp_dist hij hgi hgj)
  let r := (YoungDiagram.ofPartition p).colLen 0
  let i₀ := alphaRowMin S; let j₀ := alphaRowMax S
  let D := (Finset.range r).image (alphaDelta p i₀ j₀)
  let a := (alphaCore (p, S)).2.1; let b := (alphaCore (p, S)).2.2
  let D' := (D.erase (a + 1)).erase (b + 2); let M := D'.image (alphaShift a b)
  have hab : a ≤ b := by dsimp only [a, b] at *; omega
  have hb_le : b ≤ 2 * L - 4 := by dsimp only [b] at *; omega
  have hinj_shift : Set.InjOn (alphaShift a b) (↑D' : Set ℕ) := fun d₁ hd₁ d₂ hd₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_erase] at hd₁ hd₂
    have h := congrArg (alphaUnshift a b) heq
    rwa [alphaUnshift_alphaShift hab hd₁.2.1 hd₁.1, alphaUnshift_alphaShift hab hd₂.2.1 hd₂.1] at h
  have hμ_mem : (alphaCore (p, S)).1.2 ∈
      distinctThreeBound (2 * L - 2) (alphaCore (p, S)).1.1 := by
    rw [mem_distinctThreeBound, mem_distincts_iff_nodup]; refine ⟨M.nodup, fun y hy ↦ ?_⟩
    change y ∈ M.val at hy
    rcases Finset.mem_image.mp (Finset.mem_def.mpr hy) with ⟨d, hd', rfl⟩
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_image] at hd'
    obtain ⟨hd_ne2, hd_ne1, k, hk_r, rfl⟩ := hd'
    have hdk_bd := alphaDelta_bounds hp_dist hrow_le hij hj_col hgi hgj (Finset.mem_range.mp hk_r)
    simp only [alphaShift]; dsimp only [i₀, j₀, a, b] at *; split_ifs <;> omega
  have hsum_δ := row_sum_alphaDelta hij hj_col (by omega) hinj_δ
  have hsum_M_add : (∑ y ∈ M, y) + a + b + 6 = n := by
    let g : ℕ → ℕ := fun d ↦ d + (if d < b + 2 then 1 else 0) + (if d < a + 1 then 1 else 0)
    have hg_eq : ∀ d ∈ D', alphaShift a b d = g d := fun d hd' ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hd'; simp only [alphaShift, g]; split_ifs <;> omega
    have hg_all : ∑ d ∈ D, g d = (∑ d ∈ D, d) + j₀ + i₀ := by
      simp only [g, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
      dsimp only [D, r, i₀, j₀, a, b] at *; rw [hcj, hci]
    have hg_split : ∑ d ∈ D, g d = (∑ d ∈ D', g d) + g (b + 2) + g (a + 1) := by
      have h1 := Finset.add_sum_erase D g ha1_mem
      have h2 := Finset.add_sum_erase (D.erase (a + 1)) g
        (Finset.mem_erase.mpr ⟨by dsimp only [a, b] at *; omega, hb2_mem⟩)
      change g (a + 1) + ∑ d ∈ D.erase (a + 1), g d = ∑ d ∈ D, g d at h1
      change g (b + 2) + ∑ d ∈ D', g d = ∑ d ∈ D.erase (a + 1), g d at h2; omega
    have hab_s : a + 1 < b + 2 := by dsimp only [a, b] at *; omega
    have hba_s : ¬ b + 2 < a + 1 := by omega
    have hga1 : g (a + 1) = a + 2 := by simp only [g, hab_s, Nat.lt_irrefl, ↓reduceIte]
    have hgb2 : g (b + 2) = b + 2 := by simp only [g, hba_s, Nat.lt_irrefl, ↓reduceIte]
    rw [show ∑ y ∈ M, y = ∑ d ∈ D', g d by
      rw [Finset.sum_image hinj_shift, Finset.sum_congr rfl hg_eq]]
    dsimp only [D, r, i₀, j₀, a, b] at *; omega
  have hm_eq : (alphaCore (p, S)).1.1 = n - 6 - a - b := by
    change ∑ y ∈ M, y = n - 6 - a - b; omega
  have hab_le : a + b ≤ n - 6 := by omega
  rw [mem_hookTripleWeightSet]
  refine ⟨hμ_mem, hab, by omega, ?_⟩
  rw [hm_eq]; omega

private theorem recover_D_from_alphaCore {M n : ℕ} {p : n.Partition} {S : Finset (ℕ × ℕ)}
    (hx : (p, S) ∈ distinctHookTwoPairs M n)
    (hab : (alphaCore (p, S)).2.1 ≤ (alphaCore (p, S)).2.2) :
    (Finset.range ((YoungDiagram.ofPartition p).colLen 0)).image
        (alphaDelta p (alphaRowMin S) (alphaRowMax S)) =
      insert ((alphaCore (p, S)).2.1 + 1) (insert ((alphaCore (p, S)).2.2 + 2)
        ((alphaCore (p, S)).1.2.parts.toFinset.image
          (alphaUnshift (alphaCore (p, S)).2.1 (alphaCore (p, S)).2.2))) ∧
      alphaRowMin S = #{d ∈ (Finset.range ((YoungDiagram.ofPartition p).colLen 0)).image
        (alphaDelta p (alphaRowMin S) (alphaRowMax S)) | d < (alphaCore (p, S)).2.1 + 1} ∧
      alphaRowMax S = #{d ∈ (Finset.range ((YoungDiagram.ofPartition p).colLen 0)).image
        (alphaDelta p (alphaRowMin S) (alphaRowMax S)) | d < (alphaCore (p, S)).2.2 + 2} := by
  obtain ⟨hab_lt, _, ha1_mem, hb2_mem, hci, hcj⟩ := alphaCore_elem_props hx
  let D := (Finset.range ((YoungDiagram.ofPartition p).colLen 0)).image
    (alphaDelta p (alphaRowMin S) (alphaRowMax S))
  let a := (alphaCore (p, S)).2.1; let b := (alphaCore (p, S)).2.2
  have hTf : (alphaCore (p, S)).1.2.parts.toFinset =
      ((D.erase (a + 1)).erase (b + 2)).image (alphaShift a b) := by
    change (((D.erase (a + 1)).erase (b + 2)).image (alphaShift a b)).val.toFinset = _
    ext x; rw [Multiset.mem_toFinset, Finset.mem_def]
  have himg_back : (((D.erase (a + 1)).erase (b + 2)).image (alphaShift a b)).image
      (alphaUnshift a b) = (D.erase (a + 1)).erase (b + 2) := by
    ext d; simp only [Finset.mem_image]
    refine ⟨?_, fun hd' ↦ ⟨alphaShift a b d, ⟨d, hd', rfl⟩,
      alphaUnshift_alphaShift hab (Finset.mem_erase.mp (Finset.mem_of_mem_erase hd')).1
        (Finset.mem_erase.mp hd').1⟩⟩
    rintro ⟨y, ⟨d₀, hd₀, rfl⟩, rfl⟩
    rwa [alphaUnshift_alphaShift hab (Finset.mem_erase.mp (Finset.mem_of_mem_erase hd₀)).1
      (Finset.mem_erase.mp hd₀).1]
  rw [hTf, himg_back, Finset.insert_erase (Finset.mem_erase.mpr ⟨by omega, hb2_mem⟩),
    Finset.insert_erase ha1_mem]
  exact ⟨rfl, hci.symm, hcj.symm⟩

/-- For `L ≥ 2` and `n ≥ 6`, `alphaInjection L n` is injective on
`distinctHookTwoPairs (2 * L) n`. -/
theorem alphaInjection_injOn {L n : ℕ} (hL : 2 ≤ L) (hn : 6 ≤ n) :
    Set.InjOn (alphaInjection L n) (distinctHookTwoPairs (2 * L) n) := by
  rintro ⟨p₁, S₁⟩ hx₁ ⟨p₂, S₂⟩ hx₂ heq
  have ht₁ := alphaInjection_mapsTo hL hn hx₁
  rw [Finset.mem_coe] at hx₁ hx₂ ht₁
  simp only [alphaInjection, hx₁, hx₂, ↓reduceIte] at heq ht₁
  have hab₁ : (alphaCore (p₁, S₁)).2.1 ≤ (alphaCore (p₁, S₁)).2.2 :=
    (mem_hookTripleWeightSet.mp ht₁).2.1
  have hab₂ : (alphaCore (p₂, S₂)).2.1 ≤ (alphaCore (p₂, S₂)).2.2 := heq ▸ hab₁
  obtain ⟨hD₁, hi₁, hj₁⟩ := recover_D_from_alphaCore hx₁ hab₁
  obtain ⟨hD₂, hi₂, hj₂⟩ := recover_D_from_alphaCore hx₂ hab₂
  obtain ⟨hp₁_dist, _, hij₁, _, hgi₁, hgj₁, hS₁_eq⟩ := distinctHookTwoPairs_row_structure hx₁
  obtain ⟨hp₂_dist, _, hij₂, _, hgi₂, hgj₂, hS₂_eq⟩ := distinctHookTwoPairs_row_structure hx₂
  have hanti₁ := alphaDelta_strictAnti hp₁_dist hij₁ hgi₁ hgj₁
  have hanti₂ := alphaDelta_strictAnti hp₂_dist hij₂ hgi₂ hgj₂
  have hTf_eq : (alphaCore (p₁, S₁)).1.2.parts.toFinset =
      (alphaCore (p₂, S₂)).1.2.parts.toFinset :=
    congrArg (fun t : (Σ m : ℕ, m.Partition) × ℕ × ℕ ↦ t.1.2.parts.toFinset) heq
  have ha_eq : (alphaCore (p₁, S₁)).2.1 = (alphaCore (p₂, S₂)).2.1 := congrArg (·.2.1) heq
  have hb_eq : (alphaCore (p₁, S₁)).2.2 = (alphaCore (p₂, S₂)).2.2 := congrArg (·.2.2) heq
  have hD_eq : (Finset.range ((YoungDiagram.ofPartition p₁).colLen 0)).image
        (alphaDelta p₁ (alphaRowMin S₁) (alphaRowMax S₁)) =
      (Finset.range ((YoungDiagram.ofPartition p₂).colLen 0)).image
        (alphaDelta p₂ (alphaRowMin S₂) (alphaRowMax S₂)) := by rw [hD₁, hD₂, hTf_eq, ha_eq, hb_eq]
  have hi_eq : alphaRowMin S₁ = alphaRowMin S₂ := by rw [hi₁, hi₂, hD_eq, ha_eq]
  have hj_eq : alphaRowMax S₁ = alphaRowMax S₂ := by rw [hj₁, hj₂, hD_eq, hb_eq]
  have hr_eq : (YoungDiagram.ofPartition p₁).colLen 0 = (YoungDiagram.ofPartition p₂).colLen 0 := by
    have hc := congrArg Finset.card hD_eq
    rwa [Finset.card_image_of_injOn (injOn_range_of_strictAnti hanti₁),
      Finset.card_image_of_injOn (injOn_range_of_strictAnti hanti₂),
      Finset.card_range, Finset.card_range] at hc
  have hδ_eq : ∀ k < (YoungDiagram.ofPartition p₁).colLen 0,
      alphaDelta p₁ (alphaRowMin S₁) (alphaRowMax S₁) k =
        alphaDelta p₂ (alphaRowMin S₂) (alphaRowMax S₂) k := fun k hk ↦ by
    have hmem : alphaDelta p₁ (alphaRowMin S₁) (alphaRowMax S₁) k ∈
        (Finset.range ((YoungDiagram.ofPartition p₂).colLen 0)).image
          (alphaDelta p₂ (alphaRowMin S₂) (alphaRowMax S₂)) := by
      rw [← hD_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)
    rcases Finset.mem_image.mp hmem with ⟨m, hm_r, hm_eq⟩
    have hkm : k = m := by
      rw [← (card_filter_lt_of_strictAnti hanti₁ hk).1, hD_eq, ← hm_eq,
        (card_filter_lt_of_strictAnti hanti₂ (Finset.mem_range.mp hm_r)).1]
    exact hkm ▸ hm_eq.symm
  have hrow_eq : ∀ k, (YoungDiagram.ofPartition p₁).rowLen k =
      (YoungDiagram.ofPartition p₂).rowLen k := fun k ↦ by
    by_cases hk : k < (YoungDiagram.ofPartition p₁).colLen 0
    · have hδk := hδ_eq k hk; simp only [alphaDelta, hi_eq, hj_eq] at hδk
      have hge₁ : k ≤ alphaRowMax S₂ → 2 ≤ (YoungDiagram.ofPartition p₁).rowLen k := fun hkj ↦ by
        have := (YoungDiagram.ofPartition p₁).rowLen_anti k (alphaRowMax S₁) (hj_eq ▸ hkj); omega
      have hge₂ : k ≤ alphaRowMax S₂ → 2 ≤ (YoungDiagram.ofPartition p₂).rowLen k := fun hkj ↦ by
        have := (YoungDiagram.ofPartition p₂).rowLen_anti k (alphaRowMax S₂) hkj; omega
      by_cases h1 : k ≤ alphaRowMin S₂
      · have := hge₁ (by rw [← hi_eq] at h1; omega); have := hge₂ (by rw [← hi_eq] at h1; omega)
        simp only [h1, ↓reduceIte] at hδk; omega
      · by_cases h2 : k ≤ alphaRowMax S₂
        · have := hge₁ h2; have := hge₂ h2; simp only [h1, h2, ↓reduceIte] at hδk; omega
        · simp only [h1, h2, ↓reduceIte] at hδk; exact hδk
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (not_lt.mp hk),
        YoungDiagram.rowLen_eq_zero_of_colLen_le (not_lt.mp (hr_eq ▸ hk))]
  have hp_eq : p₁ = p₂ := YoungDiagram.ofPartition_injective (by
    ext ⟨r, c⟩; simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hrow_eq])
  subst hp_eq; exact Prod.ext rfl (by rw [hS₁_eq, hS₂_eq, hi_eq, hj_eq])

private theorem psiLeftParts_pos (k : ℕ) :
    ∀ x ∈ (1 ::ₘ 1 ::ₘ ({2 * k + 3} : Multiset ℕ)), 0 < x := fun _ hx ↦ by
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> omega

private theorem psiRightParts_pos (c d : ℕ) :
    ∀ x ∈ ((2 * c + 3) ::ₘ ({2 * d + 5} : Multiset ℕ)), 0 < x := fun _ hx ↦ by
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> omega

/-- Explicit injection $\psi : \mathcal{U} \to \mathcal{O}$ from `oddParamWeightSet L (n - 5)`
into `oddHookTwoPairs L n`, adjoining `(1^2, 2k + 3)` with marked hook-length-two cells
`{V_1(ρ), H_{2k + 3}(ρ)}` on the first summand and `(2c + 3, 2d + 5)` with marked cells
`{H_{2c + 3}(ρ), H_{2d + 5}(ρ)}` on the second summand. -/
def psiInjection (L n : ℕ) :
    (((Σ m : ℕ, m.Partition) × ℕ) ⊕ ((Σ m : ℕ, m.Partition) × ℕ × ℕ)) →
      n.Partition × Finset (ℕ × ℕ)
  | Sum.inl (⟨m, π⟩, k) =>
    if h : Sum.inl (⟨m, π⟩, k) ∈ oddParamWeightSet L (n - 5) ∧ 5 ≤ n then
      let ρ : n.Partition := π.adjoinPartsOfEq (1 ::ₘ 1 ::ₘ {2 * k + 3}) (psiLeftParts_pos k) (by
        have hw := (mem_oddParamWeightSet.mp h.1).2.2
        dsimp only at hw; simp only [Multiset.sum_cons, Multiset.sum_singleton]; omega)
      (ρ, {secondBottomVertHookCell ρ, bottomHorizHookCell ρ (2 * k + 3)})
    else (TauCeti.Nat.Partition.ones n, ∅)
  | Sum.inr (⟨m, π⟩, c, d) =>
    if h : Sum.inr (⟨m, π⟩, c, d) ∈ oddParamWeightSet L (n - 5) ∧ 5 ≤ n then
      let ρ : n.Partition := π.adjoinPartsOfEq ((2 * c + 3) ::ₘ {2 * d + 5})
        (psiRightParts_pos c d) (by
          have hw := (mem_oddParamWeightSet.mp h.1).2.2.2
          dsimp only at hw; simp only [Multiset.sum_cons, Multiset.sum_singleton]; omega)
      (ρ, {bottomHorizHookCell ρ (2 * c + 3), bottomHorizHookCell ρ (2 * d + 5)})
    else (TauCeti.Nat.Partition.ones n, ∅)

/-- Definitional formula for `Nat.Partition.psiInjection` on the left summand. -/
theorem psiInjection_inl_def (L n m : ℕ) (π : m.Partition) (k : ℕ) :
    psiInjection L n (Sum.inl (⟨m, π⟩, k)) =
      if h : Sum.inl (⟨m, π⟩, k) ∈ oddParamWeightSet L (n - 5) ∧ 5 ≤ n then
        let ρ : n.Partition := π.adjoinPartsOfEq (1 ::ₘ 1 ::ₘ {2 * k + 3})
          (fun _ hx ↦ by
            simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> omega)
          (by have hw := (mem_oddParamWeightSet.mp h.1).2.2
              dsimp only at hw; simp only [Multiset.sum_cons, Multiset.sum_singleton]; omega)
        (ρ, {secondBottomVertHookCell ρ, bottomHorizHookCell ρ (2 * k + 3)})
      else (TauCeti.Nat.Partition.ones n, ∅) := by rfl

/-- Definitional formula for `Nat.Partition.psiInjection` on the right summand. -/
theorem psiInjection_inr_def (L n m : ℕ) (π : m.Partition) (c d : ℕ) :
    psiInjection L n (Sum.inr (⟨m, π⟩, c, d)) =
      if h : Sum.inr (⟨m, π⟩, c, d) ∈ oddParamWeightSet L (n - 5) ∧ 5 ≤ n then
        let ρ : n.Partition := π.adjoinPartsOfEq ((2 * c + 3) ::ₘ {2 * d + 5})
          (fun _ hx ↦ by
            simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> omega)
          (by have hw := (mem_oddParamWeightSet.mp h.1).2.2.2
              dsimp only at hw; simp only [Multiset.sum_cons, Multiset.sum_singleton]; omega)
        (ρ, {bottomHorizHookCell ρ (2 * c + 3), bottomHorizHookCell ρ (2 * d + 5)})
      else (TauCeti.Nat.Partition.ones n, ∅) := by rfl

private theorem psiInjection_mapsTo_inl {L n m : ℕ} (hL : 2 ≤ L) (hn : 5 ≤ n) {π : m.Partition}
    {k : ℕ} (hz : Sum.inl (⟨m, π⟩, k) ∈ oddParamWeightSet L (n - 5)) :
    psiInjection L n (Sum.inl (⟨m, π⟩, k)) ∈ oddHookTwoPairs L n := by
  simp only [psiInjection, hz, hn, and_self, ↓reduceDIte]
  obtain ⟨hπ, hk_lt, _⟩ := mem_oddParamWeightSet.mp hz; dsimp only at hπ hk_lt
  have hk_bd : 2 * k + 3 ≤ 2 * L - 1 := by omega
  set ρ : n.Partition := π.adjoinPartsOfEq (1 ::ₘ 1 ::ₘ {2 * k + 3}) (psiLeftParts_pos k) _
  have hρ_bd : ρ ∈ boundedOdds L n :=
    adjoinPartsOfEq_mem_boundedOdds (by omega : L - 1 ≤ L) hπ (psiLeftParts_pos k)
      (fun x hx ↦ by
        simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨⟨0, rfl⟩, by omega⟩
        · exact ⟨⟨0, rfl⟩, by omega⟩
        · exact ⟨⟨k + 1, by omega⟩, hk_bd⟩) _
  have hρ_odd : ρ ∈ odds n := (mem_boundedOdds.mp hρ_bd).1
  have hcnt1 : 2 ≤ ρ.parts.count 1 := by rw [adjoinPartsOfEq_parts, Multiset.count_add]; simp
  have hmem_k : 2 * k + 3 ∈ ρ.parts := by rw [adjoinPartsOfEq_parts]; simp
  have hne : secondBottomVertHookCell ρ ≠ bottomHorizHookCell ρ (2 * k + 3) := fun heq ↦ by
    have hleg := congrArg (YoungDiagram.ofPartition ρ).legLength heq
    rw [legLength_secondBottomVertHookCell hcnt1,
      legLength_bottomHorizHookCell hρ_odd (by omega) hmem_k] at hleg; omega
  rw [mem_oddHookTwoPairs, Finset.mem_powersetCard]
  exact ⟨hρ_bd, Finset.insert_subset_iff.mpr ⟨secondBottomVertHookCell_mem_hookCells_two hcnt1,
    Finset.singleton_subset_iff.mpr
      (bottomHorizHookCell_mem_hookCells_two hρ_odd (by omega) hmem_k)⟩, Finset.card_pair hne⟩

/-- For `L ≥ 2` and `n ≥ 5`, `psiInjection L n` maps `oddParamWeightSet L (n - 5)` into
`oddHookTwoPairs L n`. -/
theorem psiInjection_mapsTo {L n : ℕ} (hL : 2 ≤ L) (hn : 5 ≤ n) :
    Set.MapsTo (psiInjection L n) (oddParamWeightSet L (n - 5)) (oddHookTwoPairs L n) := by
  intro z hz; rw [Finset.mem_coe] at hz ⊢
  rcases z with ⟨⟨m, π⟩, k⟩ | ⟨⟨m, π⟩, c, d⟩
  · exact psiInjection_mapsTo_inl hL hn hz
  · simp only [psiInjection, hz, hn, and_self, ↓reduceDIte]
    obtain ⟨hπ, hcd, hd_lt, _⟩ := mem_oddParamWeightSet.mp hz; dsimp only at hπ hcd hd_lt
    set ρ : n.Partition := π.adjoinPartsOfEq ((2 * c + 3) ::ₘ {2 * d + 5})
      (psiRightParts_pos c d) _
    have hρ_bd : ρ ∈ boundedOdds L n :=
      adjoinPartsOfEq_mem_boundedOdds (by omega : L - 1 ≤ L) hπ (psiRightParts_pos c d)
        (fun x hx ↦ by
          simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact ⟨⟨c + 1, by omega⟩, by omega⟩
          · exact ⟨⟨d + 2, by omega⟩, by omega⟩) _
    have hρ_odd : ρ ∈ odds n := (mem_boundedOdds.mp hρ_bd).1
    have hmem_c : 2 * c + 3 ∈ ρ.parts := by rw [adjoinPartsOfEq_parts]; simp
    have hmem_d : 2 * d + 5 ∈ ρ.parts := by rw [adjoinPartsOfEq_parts]; simp
    have hne : bottomHorizHookCell ρ (2 * c + 3) ≠ bottomHorizHookCell ρ (2 * d + 5) :=
      fun heq ↦ by
        have hsnd := congrArg Prod.snd heq
        rw [bottomHorizHookCell_def, bottomHorizHookCell_def] at hsnd; dsimp only at hsnd; omega
    rw [mem_oddHookTwoPairs, Finset.mem_powersetCard]
    exact ⟨hρ_bd, Finset.insert_subset_iff.mpr
      ⟨bottomHorizHookCell_mem_hookCells_two hρ_odd (by omega) hmem_c,
        Finset.singleton_subset_iff.mpr
          (bottomHorizHookCell_mem_hookCells_two hρ_odd (by omega) hmem_d)⟩, Finset.card_pair hne⟩

private theorem psiInjection_exists_leg_one_iff {L n : ℕ} (hL : 2 ≤ L) (hn : 5 ≤ n)
    {z : ((Σ m : ℕ, m.Partition) × ℕ) ⊕ ((Σ m : ℕ, m.Partition) × ℕ × ℕ)}
    (hz : z ∈ oddParamWeightSet L (n - 5)) :
    (∃ x ∈ (psiInjection L n z).2,
      (YoungDiagram.ofPartition (psiInjection L n z).1).legLength x = 1) ↔ z.isLeft := by
  have himg := psiInjection_mapsTo hL hn (Finset.mem_coe.mpr hz)
  have hρ_odd : (psiInjection L n z).1 ∈ odds n :=
    (mem_boundedOdds.mp (mem_oddHookTwoPairs.mp (Finset.mem_coe.mp himg)).1).1
  rcases z with ⟨⟨m, π⟩, k⟩ | ⟨⟨m, π⟩, c, d⟩
  · simp only [psiInjection, hz, hn, and_self, ↓reduceDIte, Sum.isLeft_inl, iff_true]
    set ρ := π.adjoinPartsOfEq (1 ::ₘ 1 ::ₘ {2 * k + 3}) (psiLeftParts_pos k) _
    have hcnt1 : 2 ≤ ρ.parts.count 1 := by rw [adjoinPartsOfEq_parts, Multiset.count_add]; simp
    exact ⟨secondBottomVertHookCell ρ, by simp, legLength_secondBottomVertHookCell hcnt1⟩
  · simp only [psiInjection, hz, hn, and_self, ↓reduceDIte] at hρ_odd ⊢
    set ρ := π.adjoinPartsOfEq ((2 * c + 3) ::ₘ {2 * d + 5}) (psiRightParts_pos c d) _
    have hmc : 2 * c + 3 ∈ ρ.parts := by rw [adjoinPartsOfEq_parts]; simp
    have hmd : 2 * d + 5 ∈ ρ.parts := by rw [adjoinPartsOfEq_parts]; simp
    refine ⟨fun ⟨x, hx, hleg⟩ ↦ ?_, fun h ↦ by simp at h⟩
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rw [legLength_bottomHorizHookCell hρ_odd (by omega) hmc] at hleg; omega
    · rw [Finset.mem_singleton.mp hx', legLength_bottomHorizHookCell hρ_odd (by omega) hmd] at hleg
      omega

private theorem psiInjection_injOn_inl {L n m₁ m₂ k₁ k₂ : ℕ} (hL : 2 ≤ L) (hn : 5 ≤ n)
    {π₁ : m₁.Partition} {π₂ : m₂.Partition}
    (hz₁ : Sum.inl (⟨m₁, π₁⟩, k₁) ∈ oddParamWeightSet L (n - 5))
    (hz₂ : Sum.inl (⟨m₂, π₂⟩, k₂) ∈ oddParamWeightSet L (n - 5))
    (heq : psiInjection L n (Sum.inl (⟨m₁, π₁⟩, k₁)) =
      psiInjection L n (Sum.inl (⟨m₂, π₂⟩, k₂))) :
    (Sum.inl (⟨m₁, π₁⟩, k₁) :
      ((Σ m : ℕ, m.Partition) × ℕ) ⊕ ((Σ m : ℕ, m.Partition) × ℕ × ℕ)) =
      Sum.inl (⟨m₂, π₂⟩, k₂) := by
  have himg₁ := psiInjection_mapsTo hL hn (Finset.mem_coe.mpr hz₁)
  have hρ₁_odd : (psiInjection L n (Sum.inl (⟨m₁, π₁⟩, k₁))).1 ∈ odds n :=
    (mem_boundedOdds.mp (mem_oddHookTwoPairs.mp (Finset.mem_coe.mp himg₁)).1).1
  simp only [psiInjection, hz₁, hz₂, hn, and_self, ↓reduceDIte, Prod.mk.injEq] at heq hρ₁_odd
  obtain ⟨hρ_eq, hS_eq⟩ := heq
  set ρ := π₁.adjoinPartsOfEq (1 ::ₘ 1 ::ₘ {2 * k₁ + 3}) (psiLeftParts_pos k₁) _
  have hρ_eq' : π₂.adjoinPartsOfEq (1 ::ₘ 1 ::ₘ {2 * k₂ + 3}) (psiLeftParts_pos k₂) _ = ρ :=
    hρ_eq.symm
  rw [hρ_eq'] at hS_eq
  have hcnt1 : 2 ≤ ρ.parts.count 1 := by rw [adjoinPartsOfEq_parts, Multiset.count_add]; simp
  have hmk1 : 2 * k₁ + 3 ∈ ρ.parts := by rw [adjoinPartsOfEq_parts]; simp
  have hH1_in : bottomHorizHookCell ρ (2 * k₁ + 3) ∈
      ({secondBottomVertHookCell ρ, bottomHorizHookCell ρ (2 * k₂ + 3)} : Finset (ℕ × ℕ)) := by
    rw [← hS_eq]; simp
  rcases Finset.mem_insert.mp hH1_in with hVH | hHH
  · have hleg := congrArg (YoungDiagram.ofPartition ρ).legLength hVH
    rw [legLength_bottomHorizHookCell hρ₁_odd (by omega) hmk1,
      legLength_secondBottomVertHookCell hcnt1] at hleg; omega
  · have hsnd : (2 * k₁ + 3) - 2 = (2 * k₂ + 3) - 2 := by
      simpa only [bottomHorizHookCell_def] using congrArg Prod.snd (Finset.mem_singleton.mp hHH)
    have hk_eq : k₁ = k₂ := by omega
    subst hk_eq
    have hparts := parts_eq_of_adjoinPartsOfEq_eq (hρ_eq :
      π₁.adjoinPartsOfEq (1 ::ₘ 1 ::ₘ {2 * k₁ + 3}) _ _ =
      π₂.adjoinPartsOfEq (1 ::ₘ 1 ::ₘ {2 * k₁ + 3}) _ _)
    have hm_eq : m₁ = m₂ := by rw [← π₁.parts_sum, ← π₂.parts_sum, hparts]
    subst hm_eq
    exact congrArg Sum.inl (Prod.ext (Sigma.ext rfl (heq_of_eq (Nat.Partition.ext hparts))) rfl)

/-- For `L ≥ 2` and `n ≥ 5`, `psiInjection L n` is injective on `oddParamWeightSet L (n - 5)`. -/
theorem psiInjection_injOn {L n : ℕ} (hL : 2 ≤ L) (hn : 5 ≤ n) :
    Set.InjOn (psiInjection L n) (oddParamWeightSet L (n - 5)) := by
  intro z₁ hz₁ z₂ hz₂ heq; rw [Finset.mem_coe] at hz₁ hz₂
  have hleft_eq : z₁.isLeft = z₂.isLeft := Bool.eq_iff_iff.mpr (by
    rw [← psiInjection_exists_leg_one_iff hL hn hz₁, ← psiInjection_exists_leg_one_iff hL hn hz₂,
      heq])
  rcases z₁ with ⟨⟨m₁, π₁⟩, k₁⟩ | ⟨⟨m₁, π₁⟩, c₁, d₁⟩ <;>
    rcases z₂ with ⟨⟨m₂, π₂⟩, k₂⟩ | ⟨⟨m₂, π₂⟩, c₂, d₂⟩
  · exact psiInjection_injOn_inl hL hn hz₁ hz₂ heq
  · simp at hleft_eq
  · simp at hleft_eq
  · simp only [psiInjection, hz₁, hz₂, hn, and_self, ↓reduceDIte, Prod.mk.injEq] at heq
    obtain ⟨hρ_eq, hS_eq⟩ := heq
    have hcd₁ : c₁ ≤ d₁ := (mem_oddParamWeightSet.mp hz₁).2.1
    have hcd₂ : c₂ ≤ d₂ := (mem_oddParamWeightSet.mp hz₂).2.1
    set ρ := π₁.adjoinPartsOfEq ((2 * c₁ + 3) ::ₘ {2 * d₁ + 5}) (psiRightParts_pos c₁ d₁) _
    have hρ_eq' : π₂.adjoinPartsOfEq ((2 * c₂ + 3) ::ₘ {2 * d₂ + 5}) (psiRightParts_pos c₂ d₂) _ =
      ρ := hρ_eq.symm
    rw [hρ_eq'] at hS_eq
    have himg_snd : ({2 * c₁ + 3 - 2, 2 * d₁ + 5 - 2} : Finset ℕ) =
        {2 * c₂ + 3 - 2, 2 * d₂ + 5 - 2} := by
      simpa only [Finset.image_insert, Finset.image_singleton, bottomHorizHookCell_def] using
        congrArg (fun S : Finset (ℕ × ℕ) ↦ S.image Prod.snd) hS_eq
    have hc1_m := Finset.ext_iff.mp himg_snd (2 * c₁ + 3 - 2)
    have hd1_m := Finset.ext_iff.mp himg_snd (2 * d₁ + 5 - 2)
    have hc2_m := Finset.ext_iff.mp himg_snd (2 * c₂ + 3 - 2)
    have hd2_m := Finset.ext_iff.mp himg_snd (2 * d₂ + 5 - 2)
    simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, true_iff, iff_true]
      at hc1_m hd1_m hc2_m hd2_m
    have hcc : c₁ = c₂ := by omega
    have hdd : d₁ = d₂ := by omega
    subst hcc; subst hdd; have hparts := parts_eq_of_adjoinPartsOfEq_eq hρ_eq
    have hm_eq : m₁ = m₂ := by rw [← π₁.parts_sum, ← π₂.parts_sum, hparts]
    subst hm_eq; exact congrArg Sum.inr
      (Prod.ext (Sigma.ext rfl (heq_of_eq (Nat.Partition.ext hparts))) rfl)

/-! ### Section 4: Composed Injection `ψ ∘ φ ∘ α` and Main Hook-Pair Inequalities -/
/-- Composed injection $\psi \circ \varphi \circ \alpha : \mathcal{D} \to \mathcal{O}$ from
`distinctHookTwoPairs (2 * L) n` into `oddHookTwoPairs L n`. -/
def hookTwoPairInjection (L n : ℕ) :
    n.Partition × Finset (ℕ × ℕ) → n.Partition × Finset (ℕ × ℕ) :=
  psiInjection L n ∘ phiInjection L (n - 5) ∘ alphaInjection L n
/-- Definitional formula for `Nat.Partition.hookTwoPairInjection`. -/
theorem hookTwoPairInjection_def (L n : ℕ) : hookTwoPairInjection L n =
    psiInjection L n ∘ phiInjection L (n - 5) ∘ alphaInjection L n := by rfl
@[simp, grind =] theorem hookTwoPairInjection_apply (L n : ℕ) (x : n.Partition × Finset (ℕ × ℕ)) :
    hookTwoPairInjection L n x =
      psiInjection L n (phiInjection L (n - 5) (alphaInjection L n x)) := by rfl
/-- For `L ≥ 2` and `n ≥ 6`, `hookTwoPairInjection L n` maps `distinctHookTwoPairs (2 * L) n` into
`oddHookTwoPairs L n`. -/
theorem hookTwoPairInjection_mapsTo {L n : ℕ} (hL : 2 ≤ L) (hn : 6 ≤ n) :
    Set.MapsTo (hookTwoPairInjection L n) (distinctHookTwoPairs (2 * L) n)
      (oddHookTwoPairs L n) := (psiInjection_mapsTo hL (by omega)).comp
  ((phiInjection_mapsTo hL (n - 5)).comp (alphaInjection_mapsTo hL hn))
/-- For `L ≥ 2` and `n ≥ 6`, `hookTwoPairInjection L n` is injective on
`distinctHookTwoPairs (2 * L) n`. -/
theorem hookTwoPairInjection_injOn {L n : ℕ} (hL : 2 ≤ L) (hn : 6 ≤ n) :
    Set.InjOn (hookTwoPairInjection L n) (distinctHookTwoPairs (2 * L) n) :=
  (psiInjection_injOn hL (by omega)).comp
    ((phiInjection_injOn L (n - 5)).comp (alphaInjection_injOn hL hn) (alphaInjection_mapsTo hL hn))
    ((phiInjection_mapsTo hL (n - 5)).comp (alphaInjection_mapsTo hL hn))

/-- For every integer `L ≥ 1` and `n ≥ 0`,
`#(distinctHookTwoPairs (2 * L) n) ≤ #(oddHookTwoPairs L n)`. -/
theorem card_distinctHookTwoPairs_two_mul_le {L : ℕ} (hL : 1 ≤ L) (n : ℕ) :
    #(distinctHookTwoPairs (2 * L) n) ≤ #(oddHookTwoPairs L n) := by
  rcases eq_or_lt_of_le hL with rfl | hL2
  · simp [distinctHookTwoPairs_two_left]
  · rcases lt_or_ge n 6 with hn6 | hn6
    · simp [distinctHookTwoPairs_eq_empty_of_lt_six (2 * L) hn6]
    · exact Finset.card_le_card_of_injOn (hookTwoPairInjection L n)
        (hookTwoPairInjection_mapsTo hL2 hn6) (hookTwoPairInjection_injOn hL2 hn6)

/-- Strengthened hook-pair inequality in `finsum` form: for all integers `L ≥ 1` and `n ≥ 0`,
$\sum_{m \ge 0} \binom{m}{2} b_2(2L, m, n) \le \sum_{m \ge 0} \binom{m}{2} a_2(L, m, n)$. -/
theorem sum_choose_two_distinctHookTwoCount_two_mul_le {L : ℕ} (hL : 1 ≤ L) (n : ℕ) :
    (∑ᶠ m : ℕ, m.choose 2 * distinctHookTwoCount (2 * L) m n) ≤
      ∑ᶠ m : ℕ, m.choose 2 * oddHookTwoCount L m n := by
  rw [← card_distinctHookTwoPairs, ← card_oddHookTwoPairs]
  exact card_distinctHookTwoPairs_two_mul_le hL n
/-- Strengthened hook-pair inequality truncated to `Finset.range (n + 1)` for `L ≥ 1` and
`n ≥ 0`. -/
theorem sum_range_choose_two_distinctHookTwoCount_two_mul_le {L : ℕ} (hL : 1 ≤ L) (n : ℕ) :
    (∑ m ∈ Finset.range (n + 1), m.choose 2 * distinctHookTwoCount (2 * L) m n) ≤
      ∑ m ∈ Finset.range (n + 1), m.choose 2 * oddHookTwoCount L m n := by
  rw [← finsum_choose_two_mul_distinctHookTwoCount, ← finsum_choose_two_mul_oddHookTwoCount]
  exact sum_choose_two_distinctHookTwoCount_two_mul_le hL n
/-- Proof of the Berkovich–Dhar hook-pair conjecture in `finsum` form: for all integers `L ≥ 1`
and `n ≥ 0`,
$\sum_{m \ge 0} \binom{m}{2} b_2(L, m, n) \le \sum_{m \ge 0} \binom{m}{2} a_2(L, m, n)$. -/
theorem berkovich_dhar_hook_pair_conjecture {L : ℕ} (hL : 1 ≤ L) (n : ℕ) :
    (∑ᶠ m : ℕ, m.choose 2 * distinctHookTwoCount L m n) ≤
      ∑ᶠ m : ℕ, m.choose 2 * oddHookTwoCount L m n := by
  have hmono : (∑ᶠ m : ℕ, m.choose 2 * distinctHookTwoCount L m n) ≤
      ∑ᶠ m : ℕ, m.choose 2 * distinctHookTwoCount (2 * L) m n := by
    rw [finsum_choose_two_mul_distinctHookTwoCount, finsum_choose_two_mul_distinctHookTwoCount]
    exact Finset.sum_le_sum fun m _ ↦ Nat.mul_le_mul_left _ (distinctHookTwoCount_le_two_mul L m n)
  exact hmono.trans (sum_choose_two_distinctHookTwoCount_two_mul_le hL n)
/-- Proof of the Berkovich–Dhar hook-pair conjecture truncated to `Finset.range (n + 1)` for
`L ≥ 1` and `n ≥ 0`. -/
theorem berkovich_dhar_hook_pair_conjecture_range {L : ℕ} (hL : 1 ≤ L) (n : ℕ) :
    (∑ m ∈ Finset.range (n + 1), m.choose 2 * distinctHookTwoCount L m n) ≤
      ∑ m ∈ Finset.range (n + 1), m.choose 2 * oddHookTwoCount L m n := by
  rw [← finsum_choose_two_mul_distinctHookTwoCount, ← finsum_choose_two_mul_oddHookTwoCount]
  exact berkovich_dhar_hook_pair_conjecture hL n
/-- Common largest-part bound inequality in terms of $a_2(\lceil L / 2 \rceil, m, n)$ and
$b_2(L, m, n)$ for every `L ≥ 1` and `n ≥ 0`. -/
theorem sum_choose_two_distinctHookTwoCount_le_oddHookTwoCount_ceil_half {L : ℕ} (hL : 1 ≤ L)
    (n : ℕ) : (∑ᶠ m : ℕ, m.choose 2 * distinctHookTwoCount L m n) ≤
      ∑ᶠ m : ℕ, m.choose 2 * oddHookTwoCount ((L + 1) / 2) m n := by
  have hmono : (∑ᶠ m : ℕ, m.choose 2 * distinctHookTwoCount L m n) ≤
      ∑ᶠ m : ℕ, m.choose 2 * distinctHookTwoCount (2 * ((L + 1) / 2)) m n := by
    rw [finsum_choose_two_mul_distinctHookTwoCount, finsum_choose_two_mul_distinctHookTwoCount]
    exact Finset.sum_le_sum fun m _ ↦
      Nat.mul_le_mul_left _ (distinctHookTwoCount_mono (by omega : L ≤ 2 * ((L + 1) / 2)) m n)
  exact hmono.trans (sum_choose_two_distinctHookTwoCount_two_mul_le (by omega : 1 ≤ (L + 1) / 2) n)
/-- For every fixed size `n ≥ 0` and common upper bound `L ≥ 1` on the largest part, the total
number of unordered pairs of hooks of length two in odd partitions of `n` is at least that in
distinct partitions of `n`. -/
theorem sum_choose_two_hookCount_distincts_le_odds_of_le {L : ℕ} (hL : 1 ≤ L) (n : ℕ) :
    (∑ p ∈ (distincts n).filter (fun p ↦ ∀ x ∈ p.parts, x ≤ L), (p.hookCount 2).choose 2) ≤
      ∑ p ∈ (odds n).filter (fun p ↦ ∀ x ∈ p.parts, x ≤ L), (p.hookCount 2).choose 2 := by
  rw [← boundedDistincts_def, ← boundedOdds_ceil_half_eq_filter_le,
    ← sum_range_choose_two_mul_distinctHookTwoCount_eq,
    ← finsum_choose_two_mul_distinctHookTwoCount,
    ← sum_range_choose_two_mul_oddHookTwoCount_eq, ← finsum_choose_two_mul_oddHookTwoCount]
  exact sum_choose_two_distinctHookTwoCount_le_oddHookTwoCount_ceil_half hL n

/-- Concrete non-vacuity evaluation `#(distinctHookTwoPairs 4 6) = 1` at the minimal nontrivial
benchmark `L = 2, n = 6`. -/
theorem card_distinctHookTwoPairs_four_six : #(distinctHookTwoPairs 4 6) = 1 := by
  rw [card_distinctHookTwoPairs, finsum_choose_two_mul_distinctHookTwoCount_four_six]
/-- Concrete non-vacuity evaluation `#(oddHookTwoPairs 2 6) = 2` at `L = 2, n = 6`. -/
theorem card_oddHookTwoPairs_two_six : #(oddHookTwoPairs 2 6) = 2 := by
  rw [card_oddHookTwoPairs, finsum_choose_two_mul_oddHookTwoCount_two_six]
end Nat.Partition
namespace PowerSeries
private theorem two_sub_two_geom {K : Type*} [Field K] (L : ℕ) :
    (1 - (X : K⟦X⟧) ^ (2 * L - 2)) * (1 - X ^ 2)⁻¹ = QAnalogue.qInt (X ^ 2) (L - 1) := by
  rw [show 2 * L - 2 = 2 * (L - 1) by omega]; exact one_sub_X_pow_mul_inv (by decide : 1 ≤ 2)
/-- Combinatorial proof via Glaisher's injection `Nat.Partition.phiInjection` of the strengthened
coefficientwise $q$-series inequality over any ordered field `K` for every integer `L ≥ 2`. -/
theorem qSeries_hookTwo_strengthened_combinatorial {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {L : ℕ} (hL : 2 ≤ L) : PowerSeries.CoeffLe
      ((PowerSeries.X : K⟦X⟧) * QAnalogue.qBinom PowerSeries.X (2 * L - 2) 2 *
        QAnalogue.qPochhammer (-PowerSeries.X ^ 3) PowerSeries.X (2 * L - 4))
      ((QAnalogue.qPochhammer (PowerSeries.X : K⟦X⟧) (PowerSeries.X ^ 2) (L - 1))⁻¹ *
        ((1 - PowerSeries.X ^ (2 * L - 2)) * (1 - PowerSeries.X ^ 2)⁻¹ +
          PowerSeries.X ^ 3 * QAnalogue.qBinom (PowerSeries.X ^ 2) (L - 1) 2)) := by
  rw [two_sub_two_geom]
  simpa only [map_mul, map_add, map_neg, map_pow, map_X,
    QAnalogue.map_qBinom (PowerSeries.map (Int.castRingHom K)),
    QAnalogue.map_qPochhammer (PowerSeries.map (Int.castRingHom K)),
    QAnalogue.map_qInt (PowerSeries.map (Int.castRingHom K)),
    map_ringInverse (Int.castRingHom K) (isUnit_qPochhammer_X _ _), ringInverse_eq_inv] using
      (Nat.Partition.qSeries_hookTwo_strengthened_int_combinatorial hL).map_intCast (R := K)
/-- Combinatorial proof via the restricted Glaisher injection `Nat.Partition.phiInjection (L - 1)`
of the Berkovich–Dhar coefficientwise conjecture over any ordered field `K` for `L ≥ 4`. -/
theorem berkovich_dhar_coeff_conjecture_combinatorial {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {L : ℕ} (hL : 4 ≤ L) : PowerSeries.CoeffLe
      ((PowerSeries.X : K⟦X⟧) * QAnalogue.qBinom PowerSeries.X (L - 2) 2 *
        QAnalogue.qPochhammer (-PowerSeries.X ^ 3) PowerSeries.X (L - 4))
      ((QAnalogue.qPochhammer (PowerSeries.X : K⟦X⟧) (PowerSeries.X ^ 2) L)⁻¹ *
        ((1 - PowerSeries.X ^ (2 * L - 2)) * (1 - PowerSeries.X ^ 2)⁻¹ +
          PowerSeries.X ^ 3 * QAnalogue.qBinom (PowerSeries.X ^ 2) (L - 2) 2)) := by
  rw [two_sub_two_geom]
  simpa only [map_mul, map_add, map_neg, map_pow, map_X,
    QAnalogue.map_qBinom (PowerSeries.map (Int.castRingHom K)),
    QAnalogue.map_qPochhammer (PowerSeries.map (Int.castRingHom K)),
    QAnalogue.map_qInt (PowerSeries.map (Int.castRingHom K)),
    map_ringInverse (Int.castRingHom K) (isUnit_qPochhammer_X _ _), ringInverse_eq_inv] using
      (Nat.Partition.berkovich_dhar_coeff_conjecture_int_combinatorial hL).map_intCast (R := K)
end PowerSeries
