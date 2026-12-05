module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Hofscheier, Vadym Kurylenko,
   Benjamin Nill, "A very ample lattice polytope with a non-unimodal $h^*$-vector",
   arXiv:2608.21507, https://arxiv.org/abs/2608.21507. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21507.SegFibrationQ

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Ehrhart Polynomial and $h^*$-Polynomial of $Q_a = \mathcal{P}_{15, a}$

This module computes the exact Ehrhart polynomial and $h^*$-polynomial of the segmental fibration
$Q_a = \mathcal{P}_{15, a} \subset \mathbb{R}^{31}$ and bundles all assertions of
Proposition 1.2 in `arXiv:2608.21507` for $Q = \mathcal{P}_{15, 332}$.

## Main declarations

- `Papers.arxiv_2608_21507.ehrCount_segFibration`:
  $\mathrm{ehr}_{Q_a}(k) = (k + 1)\bigl(\binom{k+29}{29} - \binom{k+14}{29}\bigr)
  + a \binom{k+14}{29}$.
- `Papers.arxiv_2608_21507.ehrCount_segFibration_binomial`:
  binomial-basis expansion
  $\mathrm{ehr}_{Q_a}(k) = \binom{k+29}{29} + 30 \sum_{j=1}^{14} \binom{k+29-j}{29}
  + (14 + a)\binom{k+14}{29}$.
- `Papers.arxiv_2608_21507.expectedHStarPoly`:
  the polynomial $1 + 30 \sum_{j=1}^{14} X^j + (14 + a) X^{15} \in \mathbb{R}[X]$.
- `Papers.arxiv_2608_21507.hasEhrhartRationalSeries_segFibration`,
  `Papers.arxiv_2608_21507.hStarPoly_segFibration`,
  `Papers.arxiv_2608_21507.proposition_1_2`: rational Ehrhart series, exact $h^*$-polynomial,
  and full statement of Proposition 1.2 for `polytopeQ`.

## Source correspondence

- `main.tex` lines 172–188: Proposition 1.2.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Pointwise Polynomial

namespace Papers.arxiv_2608_21507

open LatticePolytope

section EhrhartOfQ

private lemma odd_inf_eq_sub_of_canonical {x : Fin 30 → ℤ} {c : Fin 30 → ℕ}
    (hceq : ∑ i : Fin 30, (c i : ℤ) • cycleEdgeVec i = x)
    (hc_even : ∃ i : Fin 30, i.1 % 2 = 0 ∧ c i = 0) :
    oddModIndices.inf' oddModIndices_nonempty c =
      (intUpperBound x - intLowerBound x).toNat := by
  obtain ⟨hcw, _, _⟩ := int_weights_formula_of_sum_zsmul hceq.symm
  rcases hc_even with ⟨i₀, hi₀_even, hci₀⟩
  have hi₀_mem : i₀ ∈ evenModIndices :=
    evenModIndices_def ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_even⟩
  have hi₀_pow : (-1 : ℤ) ^ i₀.1 = 1 := by
    have : ∃ m, i₀.1 = 2 * m := ⟨i₀.1 / 2, by omega⟩
    rcases this with ⟨m, hm⟩; rw [hm, pow_mul]; norm_num
  have hc0_ge : intLowerBound x ≤ (c 0 : ℤ) :=
    ((forall_nonneg_intAltPrefix_add_iff x (c 0 : ℤ)).mp fun i ↦ by
      rw [← hcw i]; exact Int.natCast_nonneg _).1
  have hc0_le : (c 0 : ℤ) ≤ intLowerBound x := by
    have h := hcw i₀
    rw [hci₀, Nat.cast_zero, hi₀_pow, one_mul] at h
    have hle : -intAltPrefix x i₀ ≤ intLowerBound x := by
      rw [intLowerBound_def]
      exact Finset.le_sup' (fun j ↦ -intAltPrefix x j) hi₀_mem
    omega
  have hc0_eq : (c 0 : ℤ) = intLowerBound x := le_antisymm hc0_le hc0_ge
  let m : ℕ := oddModIndices.inf' oddModIndices_nonempty c
  have hm_cast : (m : ℤ) = intUpperBound x - intLowerBound x := by
    apply le_antisymm
    · have hle_all : ∀ i ∈ oddModIndices, (m : ℤ) + intLowerBound x ≤ intAltPrefix x i := by
        intro i hi
        have hi1 := (Finset.mem_filter.mp (oddModIndices_def ▸ hi)).2
        have hipow : (-1 : ℤ) ^ i.1 = -1 := by
          have : ∃ r, i.1 = 2 * r + 1 := ⟨i.1 / 2, by omega⟩
          rcases this with ⟨r, hr⟩; rw [hr, pow_succ, pow_mul]; norm_num
        have hci := hcw i
        rw [hc0_eq, hipow] at hci
        have hm_le : (m : ℤ) ≤ (c i : ℤ) :=
          Int.ofNat_le.mpr (Finset.inf'_le c hi)
        omega
      have hle_inf : (m : ℤ) + intLowerBound x ≤ intUpperBound x := by
        rw [intUpperBound_def]
        exact Finset.le_inf' oddModIndices_nonempty _ hle_all
      omega
    · obtain ⟨i₁, hi₁_mem, hi₁_eq⟩ :=
        Finset.exists_mem_eq_inf' oddModIndices_nonempty c
      have hi1 := (Finset.mem_filter.mp (oddModIndices_def ▸ hi₁_mem)).2
      have hipow : (-1 : ℤ) ^ i₁.1 = -1 := by
        have : ∃ r, i₁.1 = 2 * r + 1 := ⟨i₁.1 / 2, by omega⟩
        rcases this with ⟨r, hr⟩; rw [hr, pow_succ, pow_mul]; norm_num
      have hci := hcw i₁
      rw [hc0_eq, hipow] at hci
      have hU_le : intUpperBound x ≤ intAltPrefix x i₁ := by
        rw [intUpperBound_def]
        exact Finset.inf'_le (fun j ↦ intAltPrefix x j) hi₁_mem
      have hm_eq_i1 : (m : ℤ) = (c i₁ : ℤ) := Int.ofNat_inj.mpr hi₁_eq
      omega
  omega

private def goodCycleTuples (k : ℕ) : Finset (Fin 30 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 30 k).filter
    (fun c ↦ ∃ i : Fin 30, i.1 % 2 = 0 ∧ c i = 0)

private lemma card_goodCycleTuples (k : ℕ) :
    (goodCycleTuples k).card = (k + 29).choose 29 - (k + 14).choose 29 := by
  classical
  have hmem_tuple : ∀ c : Fin 30 → ℕ, ∑ i : Fin 30, c i = k →
      (∑ i : Fin 30, (c i : ℤ) • cycleEdgeVec i) ∈ latticeSet cycleEdgePolytope k := by
    intro c hc
    rw [mem_latticeSet, ← intCast_def, mem_smul_cycleEdgePolytope_iff_exists_weights]
    refine ⟨fun i ↦ (c i : ℝ), fun i ↦ Nat.cast_nonneg _, ?_, ?_⟩
    · rw [← Nat.cast_sum, hc]
    · rw [intCast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intCast_zsmul]
      rfl
  let e : goodCycleTuples k ≃ latticeSet cycleEdgePolytope k :=
    { toFun := fun ⟨c, hc⟩ ↦
        ⟨∑ i : Fin 30, (c i : ℤ) • cycleEdgeVec i,
          hmem_tuple c (Finset.Nat.mem_antidiagonalTuple.mp (Finset.mem_filter.mp hc).1)⟩
      invFun := fun ⟨x, hx⟩ ↦
        ⟨(existsUnique_canonical_tuple_of_mem_latticeSet hx).choose, by
          have hspec := (existsUnique_canonical_tuple_of_mem_latticeSet hx).choose_spec.1
          rw [goodCycleTuples, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
          exact ⟨hspec.1, hspec.2.2⟩⟩
      left_inv := fun ⟨c, hc⟩ ↦ by
        apply Subtype.ext
        rw [goodCycleTuples, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hc
        have hx := hmem_tuple c hc.1
        have huniq := (existsUnique_canonical_tuple_of_mem_latticeSet hx).choose_spec.2
        exact (huniq c ⟨hc.1, rfl, hc.2⟩).symm
      right_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        exact (existsUnique_canonical_tuple_of_mem_latticeSet hx).choose_spec.1.2.1 }
  have hcard : (goodCycleTuples k).card = ehrCount cycleEdgePolytope k := by
    rw [ehrCount_def, ← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card,
      Fintype.card_coe]
  rw [hcard, ehrCount_cycleEdgePolytope]

private lemma sum_odd_inf_goodCycleTuples (k : ℕ) :
    ∑ c ∈ goodCycleTuples k, oddModIndices.inf' oddModIndices_nonempty c =
      (k + 14).choose 29 := by
  classical
  have hle_k : ∀ c ∈ goodCycleTuples k,
      oddModIndices.inf' oddModIndices_nonempty c ≤ k := fun c hc ↦ by
    have hsum : ∑ i : Fin 30, c i = k :=
      Finset.Nat.mem_antidiagonalTuple.mp (Finset.mem_filter.mp hc).1
    have h1mem : (1 : Fin 30) ∈ oddModIndices :=
      oddModIndices_def ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ (1 : Fin 30), rfl⟩
    calc oddModIndices.inf' oddModIndices_nonempty c
        ≤ c 1 := Finset.inf'_le c h1mem
      _ ≤ ∑ i : Fin 30, c i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (1 : Fin 30))
      _ = k := hsum
  have hrewrite : ∀ c ∈ goodCycleTuples k,
      oddModIndices.inf' oddModIndices_nonempty c =
        ∑ m ∈ Finset.range (k + 1),
          if m < oddModIndices.inf' oddModIndices_nonempty c then 1 else 0 := fun c hc ↦ by
    have hle := hle_k c hc
    set N := oddModIndices.inf' oddModIndices_nonempty c
    rw [← Finset.card_filter]
    have hflt : (Finset.range (k + 1)).filter (fun m ↦ m < N) = Finset.range N := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hflt, Finset.card_range]
  have hswap :
      (∑ c ∈ goodCycleTuples k, oddModIndices.inf' oddModIndices_nonempty c) =
        ∑ m ∈ Finset.range (k + 1),
          ((goodCycleTuples k).filter
            (fun c ↦ m < oddModIndices.inf' oddModIndices_nonempty c)).card := by
    calc ∑ c ∈ goodCycleTuples k, oddModIndices.inf' oddModIndices_nonempty c
        = ∑ c ∈ goodCycleTuples k, ∑ m ∈ Finset.range (k + 1),
            if m < oddModIndices.inf' oddModIndices_nonempty c then 1 else 0 :=
          Finset.sum_congr rfl hrewrite
      _ = ∑ m ∈ Finset.range (k + 1), ∑ c ∈ goodCycleTuples k,
            if m < oddModIndices.inf' oddModIndices_nonempty c then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ m ∈ Finset.range (k + 1),
            ((goodCycleTuples k).filter
              (fun c ↦ m < oddModIndices.inf' oddModIndices_nonempty c)).card := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← Finset.card_filter]
  have heven_odd_union : evenModIndices ∪ oddModIndices = Finset.univ := by
    ext i
    rw [evenModIndices_def, oddModIndices_def]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (by omega)
  have heven_odd_disj : Disjoint evenModIndices oddModIndices := by
    rw [evenModIndices_def, oddModIndices_def]
    exact Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by omega
  have hlayer : ∀ m : ℕ,
      ((goodCycleTuples k).filter
        (fun c ↦ m < oddModIndices.inf' oddModIndices_nonempty c)).card =
        (k - 15 * m + 14).choose 29 - (k - 15 * (m + 1) + 14).choose 29 := fun m ↦ by
    set S := (goodCycleTuples k).filter
      (fun c ↦ m < oddModIndices.inf' oddModIndices_nonempty c)
    by_cases hkm : 15 * (m + 1) ≤ k
    · let f : S ≃ goodCycleTuples (k - 15 * (m + 1)) :=
        { toFun := fun ⟨c, hc⟩ ↦
            ⟨fun i ↦ if i.1 % 2 = 1 then c i - (m + 1) else c i, by
              simp only [S, goodCycleTuples, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple,
                Finset.lt_inf'_iff] at hc
              rcases hc with ⟨⟨hsum, ⟨i₀, hi₀, hci₀⟩⟩, hodd_gt⟩
              simp only [goodCycleTuples, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
              refine ⟨?_, ⟨i₀, hi₀, by simp [hi₀, hci₀]⟩⟩
              have hsplit : ∑ i : Fin 30, c i =
                  (∑ i ∈ evenModIndices, c i) + (∑ i ∈ oddModIndices, c i) := by
                rw [← heven_odd_union, Finset.sum_union heven_odd_disj]
              have hsplit' : ∑ i : Fin 30, (if i.1 % 2 = 1 then c i - (m + 1) else c i) =
                  (∑ i ∈ evenModIndices, c i) +
                    (∑ i ∈ oddModIndices, (c i - (m + 1))) := by
                rw [← heven_odd_union, Finset.sum_union heven_odd_disj]
                refine congrArg₂ (· + ·)
                  (Finset.sum_congr rfl fun i hi ↦ ?_)
                  (Finset.sum_congr rfl fun i hi ↦ ?_)
                · have hi0 := (Finset.mem_filter.mp (evenModIndices_def ▸ hi)).2
                  simp [show i.1 % 2 ≠ 1 by omega]
                · have hi1 := (Finset.mem_filter.mp (oddModIndices_def ▸ hi)).2
                  simp [hi1]
              have hodd_add : (∑ i ∈ oddModIndices, (c i - (m + 1))) + 15 * (m + 1) =
                  ∑ i ∈ oddModIndices, c i := by
                have h15 : 15 * (m + 1) = ∑ _ ∈ oddModIndices, (m + 1) := by
                  simp [card_oddModIndices]
                rw [h15, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                have hlt := hodd_gt i hi
                omega
              omega⟩
          invFun := fun ⟨d, hd⟩ ↦
            ⟨fun i ↦ if i.1 % 2 = 1 then d i + (m + 1) else d i, by
              simp only [goodCycleTuples, Finset.mem_filter,
                Finset.Nat.mem_antidiagonalTuple] at hd
              rcases hd with ⟨hsum, ⟨i₀, hi₀, hdi₀⟩⟩
              simp only [S, goodCycleTuples, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple,
                Finset.lt_inf'_iff]
              refine ⟨⟨?_, ⟨i₀, hi₀, by simp [hi₀, hdi₀]⟩⟩, fun i hi ↦ ?_⟩
              · have hsplit : ∑ i : Fin 30, d i =
                    (∑ i ∈ evenModIndices, d i) + (∑ i ∈ oddModIndices, d i) := by
                  rw [← heven_odd_union, Finset.sum_union heven_odd_disj]
                have hsplit' : ∑ i : Fin 30, (if i.1 % 2 = 1 then d i + (m + 1) else d i) =
                    (∑ i ∈ evenModIndices, d i) +
                      (∑ i ∈ oddModIndices, (d i + (m + 1))) := by
                  rw [← heven_odd_union, Finset.sum_union heven_odd_disj]
                  refine congrArg₂ (· + ·)
                    (Finset.sum_congr rfl fun i hi ↦ ?_)
                    (Finset.sum_congr rfl fun i hi ↦ ?_)
                  · have hi0 := (Finset.mem_filter.mp (evenModIndices_def ▸ hi)).2
                    simp [show i.1 % 2 ≠ 1 by omega]
                  · have hi1 := (Finset.mem_filter.mp (oddModIndices_def ▸ hi)).2
                    simp [hi1]
                have hodd_add : ∑ i ∈ oddModIndices, (d i + (m + 1)) =
                    (∑ i ∈ oddModIndices, d i) + 15 * (m + 1) := by
                  rw [Finset.sum_add_distrib]
                  simp [card_oddModIndices]
                omega
              · have hi1 := (Finset.mem_filter.mp (oddModIndices_def ▸ hi)).2
                simp [hi1]; omega⟩
          left_inv := fun ⟨c, hc⟩ ↦ by
            apply Subtype.ext; funext i
            simp only [S, Finset.mem_filter, Finset.lt_inf'_iff] at hc
            by_cases hi : i.1 % 2 = 1
            · have hlt := hc.2 i (oddModIndices_def ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
              simp [hi]; omega
            · simp [hi]
          right_inv := fun ⟨d, hd⟩ ↦ by
            apply Subtype.ext; funext i
            by_cases hi : i.1 % 2 = 1 <;> simp [hi] }
      have hcardS : S.card = (goodCycleTuples (k - 15 * (m + 1))).card := by
        rw [← Fintype.card_coe, Fintype.card_congr f, Fintype.card_coe]
      rw [hcardS, card_goodCycleTuples,
        show k - 15 * (m + 1) + 29 = k - 15 * m + 14 by omega]
    · have hemp : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro c hc
        simp only [S, goodCycleTuples, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple,
          Finset.lt_inf'_iff] at hc
        rcases hc with ⟨⟨hsum, _⟩, hodd_gt⟩
        have hsum_ge : 15 * (m + 1) ≤ ∑ i ∈ oddModIndices, c i := by
          calc 15 * (m + 1) = ∑ _ ∈ oddModIndices, (m + 1) := by simp [card_oddModIndices]
            _ ≤ ∑ i ∈ oddModIndices, c i :=
              Finset.sum_le_sum fun i hi ↦ hodd_gt i hi
        have hsum_le : ∑ i ∈ oddModIndices, c i ≤ ∑ i : Fin 30, c i :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        omega
      rw [hemp, Finset.card_empty,
        Nat.choose_eq_zero_of_lt (show k - 15 * m + 14 < 29 by omega),
        Nat.choose_eq_zero_of_lt (show k - 15 * (m + 1) + 14 < 29 by omega)]
  rw [hswap, Finset.sum_congr rfl fun m _ ↦ hlayer m]
  have hanti : Antitone (fun m ↦ (k - 15 * m + 14).choose 29) := fun a b hab ↦
    Nat.choose_le_choose 29 (by omega)
  have htele : ∀ n : ℕ,
      (∑ m ∈ Finset.range n,
        ((k - 15 * m + 14).choose 29 - (k - 15 * (m + 1) + 14).choose 29)) =
        (k - 15 * 0 + 14).choose 29 - (k - 15 * n + 14).choose 29 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : (k - 15 * (n + 1) + 14).choose 29 ≤ (k - 15 * n + 14).choose 29 :=
        hanti (Nat.le_succ n)
      have h2 : (k - 15 * n + 14).choose 29 ≤ (k - 15 * 0 + 14).choose 29 :=
        hanti (Nat.zero_le n)
      omega
  have h0 : k - 15 * (k + 1) + 14 = 14 := by omega
  have hch0 : (14 : ℕ).choose 29 = 0 := by decide
  have hk0 : k - 15 * 0 + 14 = k + 14 := by omega
  rw [htele (k + 1), h0, hch0, hk0, Nat.sub_zero]

/-- Exact Ehrhart count of the segmental fibration $Q_a = \mathcal{P}_{15, a}$:
$\mathrm{ehr}_{Q_a}(k) = (k + 1)\bigl(\binom{k+29}{29} - \binom{k+14}{29}\bigr)
+ a \binom{k+14}{29}$ for all $k \in \mathbb{N}$. -/
theorem ehrCount_segFibration (a k : ℕ) :
    ehrCount (segFibration a) k =
      (k + 1) * ((k + 29).choose 29 - (k + 14).choose 29) + a * (k + 14).choose 29 := by
  classical
  let fiberSize : (Fin 30 → ℕ) → ℕ := fun c ↦
    (k + 1) + a * (oddModIndices.inf' oddModIndices_nonempty c)
  let S : Finset (Σ _ : Fin 30 → ℕ, ℕ) :=
    (goodCycleTuples k).sigma (fun c ↦ Finset.range (fiberSize c))
  let e : latticeSet (segFibration a) k ≃ S :=
    { toFun := fun ⟨z, hz⟩ ↦
        let x : Fin 30 → ℤ := fun i ↦ z i.castSucc
        let y : ℤ := z (Fin.last 30)
        have hz' : liftVec31 x y ∈ latticeSet (segFibration a) k := by
          rw [liftVec31_eq_self]
          exact hz
        have hmem := mem_latticeSet_segFibration_iff.mp hz'
        let c := (existsUnique_canonical_tuple_of_mem_latticeSet hmem.1).choose
        let r : ℕ := (y - (a : ℤ) * intLowerBound x).toNat
        ⟨⟨c, r⟩, by
          have hspec := (existsUnique_canonical_tuple_of_mem_latticeSet hmem.1).choose_spec.1
          have hinf : oddModIndices.inf' oddModIndices_nonempty c =
              (intUpperBound x - intLowerBound x).toNat :=
            odd_inf_eq_sub_of_canonical hspec.2.1 hspec.2.2
          have hlu : intLowerBound x ≤ intUpperBound x :=
            (mem_latticeSet_cycleEdgePolytope_iff.mp hmem.1).2.2
          have hylo := hmem.2.1
          have hyhi := hmem.2.2
          rw [Finset.mem_sigma, goodCycleTuples, Finset.mem_filter,
            Finset.Nat.mem_antidiagonalTuple, Finset.mem_range]
          refine ⟨⟨hspec.1, hspec.2.2⟩, ?_⟩
          have hsub_toNat : ((intUpperBound x - intLowerBound x).toNat : ℤ) =
              intUpperBound x - intLowerBound x :=
            Int.toNat_of_nonneg (sub_nonneg.mpr hlu)
          dsimp only [fiberSize]
          rw [hinf]
          zify
          rw [hsub_toNat, mul_sub]
          omega⟩
      invFun := fun ⟨⟨c, r⟩, hcr⟩ ↦
        let x : Fin 30 → ℤ := ∑ i : Fin 30, (c i : ℤ) • cycleEdgeVec i
        let y : ℤ := (a : ℤ) * intLowerBound x + (r : ℤ)
        ⟨liftVec31 x y, by
          rw [Finset.mem_sigma, goodCycleTuples, Finset.mem_filter,
            Finset.Nat.mem_antidiagonalTuple, Finset.mem_range] at hcr
          have hxB : x ∈ latticeSet cycleEdgePolytope k := by
            rw [mem_latticeSet, ← intCast_def, mem_smul_cycleEdgePolytope_iff_exists_weights]
            refine ⟨fun i ↦ (c i : ℝ), fun i ↦ Nat.cast_nonneg _, ?_, ?_⟩
            · rw [← Nat.cast_sum, hcr.1.1]
            · simp only [x, intCast_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [intCast_zsmul]
              rfl
          have hinf : oddModIndices.inf' oddModIndices_nonempty c =
              (intUpperBound x - intLowerBound x).toNat :=
            odd_inf_eq_sub_of_canonical rfl hcr.1.2
          have hlu : intLowerBound x ≤ intUpperBound x :=
            (mem_latticeSet_cycleEdgePolytope_iff.mp hxB).2.2
          have hr_lt := hcr.2
          dsimp only [fiberSize] at hr_lt
          rw [hinf] at hr_lt
          have hsub_toNat : ((intUpperBound x - intLowerBound x).toNat : ℤ) =
              intUpperBound x - intLowerBound x :=
            Int.toNat_of_nonneg (sub_nonneg.mpr hlu)
          have hr_lt' : (r : ℤ) < (k : ℤ) + 1 + (a : ℤ) * (intUpperBound x - intLowerBound x) := by
            zify at hr_lt
            rwa [hsub_toNat] at hr_lt
          rw [mul_sub] at hr_lt'
          refine mem_latticeSet_segFibration_iff.mpr ⟨hxB, ?_, ?_⟩
          · dsimp only [y]; omega
          · dsimp only [y]; omega⟩
      left_inv := fun ⟨z, hz⟩ ↦ by
        apply Subtype.ext
        let x : Fin 30 → ℤ := fun i ↦ z i.castSucc
        let y : ℤ := z (Fin.last 30)
        have hz' : liftVec31 x y ∈ latticeSet (segFibration a) k := by
          rw [liftVec31_eq_self]
          exact hz
        have hmem := mem_latticeSet_segFibration_iff.mp hz'
        have hceq : (∑ i : Fin 30,
            ((existsUnique_canonical_tuple_of_mem_latticeSet hmem.1).choose i : ℤ) •
              cycleEdgeVec i) = x :=
          (existsUnique_canonical_tuple_of_mem_latticeSet hmem.1).choose_spec.1.2.1
        have hylo := hmem.2.1
        have hry : (a : ℤ) * intLowerBound x + ((y - (a : ℤ) * intLowerBound x).toNat : ℤ) = y := by
          omega
        dsimp only
        rw [hceq, hry]
        exact liftVec31_eq_self z
      right_inv := fun ⟨⟨c, r⟩, hcr⟩ ↦ by
        rw [Finset.mem_sigma, goodCycleTuples, Finset.mem_filter,
          Finset.Nat.mem_antidiagonalTuple] at hcr
        let x : Fin 30 → ℤ := ∑ i : Fin 30, (c i : ℤ) • cycleEdgeVec i
        let y : ℤ := (a : ℤ) * intLowerBound x + (r : ℤ)
        have hxB : x ∈ latticeSet cycleEdgePolytope k := by
          rw [mem_latticeSet, ← intCast_def, mem_smul_cycleEdgePolytope_iff_exists_weights]
          refine ⟨fun i ↦ (c i : ℝ), fun i ↦ Nat.cast_nonneg _, ?_, ?_⟩
          · rw [← Nat.cast_sum, hcr.1.1]
          · simp only [x, intCast_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [intCast_zsmul]
            rfl
        have hcast : (fun i : Fin 30 ↦ liftVec31 x y i.castSucc) = x :=
          funext fun i ↦ liftVec31_castSucc x y i
        have hxCast :
            (fun i : Fin 30 ↦ liftVec31 x y i.castSucc) ∈ latticeSet cycleEdgePolytope k :=
          Eq.mp (congrArg (· ∈ latticeSet cycleEdgePolytope k) hcast.symm) hxB
        have hc_eq : (existsUnique_canonical_tuple_of_mem_latticeSet hxCast).choose = c :=
          ((existsUnique_canonical_tuple_of_mem_latticeSet hxCast).choose_spec.2 c
            ⟨hcr.1.1, hcast.symm, hcr.1.2⟩).symm
        have hr_eq : (((a : ℤ) * intLowerBound x + (r : ℤ) -
            (a : ℤ) * intLowerBound x).toNat) = r := by omega
        apply Subtype.ext
        ext
        · dsimp only
          exact congrFun hc_eq _
        · dsimp only
          rw [liftVec31_last, hcast]
          exact heq_of_eq hr_eq }
  have hehr : ehrCount (segFibration a) k = S.card := by
    rw [ehrCount_def, ← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card,
      Fintype.card_coe]
  rw [hehr, Finset.card_sigma]
  simp_rw [Finset.card_range, fiberSize]
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
    card_goodCycleTuples, sum_odd_inf_goodCycleTuples, mul_comm _ (k + 1)]

private lemma hockey_stick_29 (k : ℕ) :
    (∑ j ∈ Finset.range 15, (k + 29 - j).choose 29) + (k + 15).choose 30 =
      (k + 30).choose 30 := by
  have hgen : ∀ n : ℕ, n ≤ 15 →
      (∑ j ∈ Finset.range n, (k + 29 - j).choose 29) + (k + 30 - n).choose 30 =
        (k + 30).choose 30 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, add_assoc]
      have hstep : (k + 29 - n).choose 29 + (k + 30 - (n + 1)).choose 30 =
          (k + 30 - n).choose 30 := by
        have h1 : k + 30 - n = (k + 29 - n) + 1 := by omega
        have h2 : k + 30 - (n + 1) = k + 29 - n := by omega
        rw [h1, h2, Nat.choose_succ_succ, add_comm]
      rw [hstep]
      exact ih (by omega)
  simpa using hgen 15 le_rfl

/-- Binomial-basis expansion of `ehrCount (segFibration a) k` in dimension $29$. -/
theorem ehrCount_segFibration_binomial (a k : ℕ) :
    ehrCount (segFibration a) k =
      (k + 29).choose 29 +
        30 * (∑ j ∈ Finset.Icc 1 14, (k + 29 - j).choose 29) +
        (14 + a) * (k + 14).choose 29 := by
  rw [ehrCount_segFibration]
  have hle : (k + 14).choose 29 ≤ (k + 29).choose 29 :=
    Nat.choose_le_choose 29 (by omega)
  have hmul30 : 30 * (k + 30).choose 30 = (k + 30) * (k + 29).choose 29 := by
    have h := Nat.add_one_mul_choose_eq (k + 29) 29
    rw [Nat.mul_comm 30, ← h]
  have hmul15 : 30 * (k + 15).choose 30 = (k + 15) * (k + 14).choose 29 := by
    have h := Nat.add_one_mul_choose_eq (k + 14) 29
    rw [Nat.mul_comm 30, ← h]
  have hhs := hockey_stick_29 k
  have hsplit : ∑ j ∈ Finset.range 15, (k + 29 - j).choose 29 =
      (k + 29).choose 29 + ∑ j ∈ Finset.Icc 1 14, (k + 29 - j).choose 29 := by
    have hrange15 : Finset.range 15 = insert 0 (Finset.Icc 1 14) := by decide
    have hnotmem : 0 ∉ Finset.Icc 1 14 := by decide
    rw [hrange15, Finset.sum_insert hnotmem, Nat.sub_zero]
  apply Int.ofNat_inj.mp
  push_cast [Nat.cast_sub hle] at hmul30 hmul15 hhs hsplit ⊢
  linarith

end EhrhartOfQ

section HStarAndProposition12

/-- The explicit $h^*$-polynomial $1 + 30 \sum_{j=1}^{14} X^j + (14 + a) X^{15} \in \mathbb{R}[X]$
of $Q_a = \mathcal{P}_{15, a}$. -/
noncomputable def expectedHStarPoly (a : ℕ) : ℝ[X] :=
  1 + Polynomial.C (30 : ℝ) * (∑ j ∈ Finset.Icc 1 14, Polynomial.X ^ j) +
    Polynomial.C ((14 + a : ℕ) : ℝ) * Polynomial.X ^ 15

/-- Definitional characterization of `expectedHStarPoly`. -/
theorem expectedHStarPoly_def (a : ℕ) :
    expectedHStarPoly a =
      1 + Polynomial.C (30 : ℝ) * (∑ j ∈ Finset.Icc 1 14, Polynomial.X ^ j) +
        Polynomial.C ((14 + a : ℕ) : ℝ) * Polynomial.X ^ 15 := by rfl

/-- Coefficient formula for `expectedHStarPoly a`. -/
theorem coeff_expectedHStarPoly (a j : ℕ) :
    (expectedHStarPoly a).coeff j =
      if j = 0 then 1
      else if j ∈ Finset.Icc 1 14 then 30
      else if j = 15 then ((14 + a : ℕ) : ℝ)
      else 0 := by
  rw [expectedHStarPoly_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  by_cases hj0 : j = 0
  · subst hj0; simp
  · by_cases hj14 : j ∈ Finset.Icc 1 14
    · have hj15 : j ≠ 15 := by
        have := Finset.mem_Icc.mp hj14; omega
      have hsum : (∑ x ∈ Finset.Icc 1 14, if j = x then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro x _ hxj; simp [hxj.symm]
        · intro hmem; exact absurd hj14 hmem
      simp [hj0, hj14, hj15, hsum]
    · have hsum : (∑ x ∈ Finset.Icc 1 14, if j = x then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hxj : j ≠ x := fun h ↦ hj14 (h ▸ hx)
          simp [hxj]
      by_cases hj15 : j = 15
      · simp [hj15]
      · simp [hj0, hj14, hj15, hsum]

/-- Degree bound `natDegree (expectedHStarPoly a) ≤ 15`. -/
theorem natDegree_expectedHStarPoly_le (a : ℕ) : (expectedHStarPoly a).natDegree ≤ 15 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
  rw [coeff_expectedHStarPoly]
  have hn0 : n ≠ 0 := by omega
  have hn15 : n ≠ 15 := by omega
  have hn14 : n ∉ Finset.Icc 1 14 := by simp; omega
  simp [hn0, hn14, hn15]

/-- `segFibration a` has a rational Ehrhart series and its $h^*$-polynomial is
`expectedHStarPoly a`. -/
theorem hasEhrhartRationalSeries_and_hStarPoly_segFibration (a : ℕ) :
    HasEhrhartRationalSeries (segFibration a) ∧
      hStarPoly (segFibration a) = expectedHStarPoly a := by
  have hdim : affineDim (segFibration a) = 29 := affineDim_segFibration a
  have hdeg : (expectedHStarPoly a).natDegree ≤ affineDim (segFibration a) := by
    rw [hdim]; exact (natDegree_expectedHStarPoly_le a).trans (by omega)
  refine hStarPoly_eq_of_ehrCount_eq_sum_choose hdeg fun m ↦ ?_
  rw [hdim, ehrCount_segFibration_binomial]
  have hrange30 : Finset.range 30 = insert 0 (insert 15 (Finset.Icc 1 14 ∪ Finset.Icc 16 29)) := by
    decide
  have h0_not : (0 : ℕ) ∉ insert 15 (Finset.Icc 1 14 ∪ Finset.Icc 16 29) := by decide
  have h15_not : (15 : ℕ) ∉ Finset.Icc 1 14 ∪ Finset.Icc 16 29 := by decide
  have hdisj : Disjoint (Finset.Icc 1 14) (Finset.Icc 16 29) := by decide
  rw [hrange30, Finset.sum_insert h0_not, Finset.sum_insert h15_not, Finset.sum_union hdisj]
  have htail : ∑ j ∈ Finset.Icc 16 29,
      (expectedHStarPoly a).coeff j * ((m + 29 - j).choose 29 : ℝ) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hj_mem := Finset.mem_Icc.mp hj
      have hj0 : j ≠ 0 := by omega
      have hj15 : j ≠ 15 := by omega
      have hj14 : j ∉ Finset.Icc 1 14 := by simp; omega
      simp [coeff_expectedHStarPoly, hj0, hj14, hj15]
  have hmid : ∑ j ∈ Finset.Icc 1 14,
      (expectedHStarPoly a).coeff j * ((m + 29 - j).choose 29 : ℝ) =
      30 * ∑ j ∈ Finset.Icc 1 14, ((m + 29 - j).choose 29 : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_mem := Finset.mem_Icc.mp hj
    have hj0 : j ≠ 0 := by omega
    simp [coeff_expectedHStarPoly, hj0, hj]
  rw [htail, add_zero, hmid]
  have hc0 : (expectedHStarPoly a).coeff 0 = 1 := by simp [coeff_expectedHStarPoly]
  have hc15 : (expectedHStarPoly a).coeff 15 = ((14 + a : ℕ) : ℝ) := by
    simp [coeff_expectedHStarPoly]
  rw [hc0, hc15, Nat.sub_zero, show m + 29 - 15 = m + 14 by omega]
  push_cast
  ring

/-- `segFibration a` has a rational Ehrhart series in dimension $29$. -/
theorem hasEhrhartRationalSeries_segFibration (a : ℕ) :
    HasEhrhartRationalSeries (segFibration a) :=
  (hasEhrhartRationalSeries_and_hStarPoly_segFibration a).1

/-- Exact $h^*$-polynomial of `segFibration a`:
$h^*(Q_a; X) = 1 + 30 \sum_{j=1}^{14} X^j + (14 + a) X^{15}$. -/
theorem hStarPoly_segFibration (a : ℕ) :
    hStarPoly (segFibration a) = expectedHStarPoly a :=
  (hasEhrhartRationalSeries_and_hStarPoly_segFibration a).2

/-- **Proposition 1.2** (`arXiv:2608.21507`, lines 172–188):
The $29$-dimensional lattice polytope $Q = \mathcal{P}_{15, 332} \subset \mathbb{R}^{31}$ has
$60$ vertices, is very ample, does not have the integer decomposition property, and has
$h^*$-polynomial $h^*_Q(t) = 1 + 30(t + t^2 + \dots + t^{14}) + 346 t^{15}$. -/
theorem proposition_1_2 :
    IsLatticePolytope polytopeQ ∧
      affineDim polytopeQ = 29 ∧
      Set.ncard (polytopeQ.extremePoints ℝ) = 60 ∧
      IsVeryAmple polytopeQ ∧
      ¬ HasIDP polytopeQ ∧
      hStarPoly polytopeQ =
        1 + Polynomial.C (30 : ℝ) * (∑ j ∈ Finset.Icc 1 14, Polynomial.X ^ j) +
          Polynomial.C (346 : ℝ) * Polynomial.X ^ 15 := by
  rw [polytopeQ_def]
  refine ⟨isLatticePolytope_segFibration 332,
    affineDim_segFibration 332,
    card_extremePoints_segFibration 332,
    isVeryAmple_segFibration (by decide),
    not_hasIDP_segFibration (by decide), ?_⟩
  rw [hStarPoly_segFibration, expectedHStarPoly_def]
  norm_num

end HStarAndProposition12

end Papers.arxiv_2608_21507
