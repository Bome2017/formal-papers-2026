module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoqing Wang, "The universal zero-sum
   invariant and weighted zero-sum for infinite abelian groups II", arXiv:2607.02132 (v1),
   https://arxiv.org/abs/2607.02132v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02132.Lifting

import Mathlib.Tactic.FinCases
import Papers.arxiv_2607_02132.RankTwoDavenport

/-!
# Rank-Two Lifting Witnesses for Non-Minimality of $\mathcal{A}(G)$

Constructs explicit Lemma 3.4 lifting witnesses in $\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/4\mathbb{Z}$ and $\mathbb{Z}/5\mathbb{Z} \times \mathbb{Z}/5\mathbb{Z}$ and deduces
non-minimality of $\mathcal{A}(G)$ for both groups, supplying the rank-$\ge 2$ exponent-$4$ and
exponent-$5$ inputs to Theorem A of Guoqing Wang, *The universal zero-sum invariant and weighted
zero-sum for infinite abelian groups II* (`arXiv:2607.02132v1`).

All declarations live strictly inside `namespace Papers.arxiv_2607_02132` under standard Lean
axioms.

## Main declarations

* `zmod_two_prod_zmod_four_lifting_witness`: Lemma 3.4 witness in
  $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$.
* `not_isMinimalDavenportSet_zmod_two_prod_zmod_four`: non-minimality of
  $\mathcal{A}(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z})$.
* `zmod_five_prod_zmod_five_lifting_witness`: Lemma 3.4 witness in
  $\mathbb{Z}/5\mathbb{Z} \times \mathbb{Z}/5\mathbb{Z}$.
* `not_isMinimalDavenportSet_zmod_five_prod_zmod_five`: non-minimality of
  $\mathcal{A}(\mathbb{Z}/5\mathbb{Z} \times \mathbb{Z}/5\mathbb{Z})$.

## Source correspondence

`UniversalZeroSumInvariantII.tex` (`arXiv:2607.02132v1`, Section 1):
* Rank-$\ge 2$ exponent-$4$ and exponent-$5$ necessity cases of Theorem A —
  `zmod_two_prod_zmod_four_lifting_witness`, `not_isMinimalDavenportSet_zmod_two_prod_zmod_four`,
  `zmod_five_prod_zmod_five_lifting_witness`, `not_isMinimalDavenportSet_zmod_five_prod_zmod_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02132

open AddCommGroup

section RankTwoNegative

/-- Explicit Lemma 3.4 witness $W \in \mathcal{A}(\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/4\mathbb{Z})$ of length $\mathrm{D}(\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/4\mathbb{Z}) - 1 = 4$ with $\Sigma(W) = \mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/4\mathbb{Z}$ and non-isolatability on single-term extensions. -/
theorem zmod_two_prod_zmod_four_lifting_witness :
    ∃ W ∈ minimalZeroSumSequences (ZMod 2 × ZMod 4),
      W.card = davenportConstant (ZMod 2 × ZMod 4) - 1 ∧
      subseqSums W = Set.univ ∧
      ∀ x : ZMod 2 × ZMod 4, ∃ U ≤ x ::ₘ W, IsMinimalZeroSum U ∧ U ≠ W := by
  let w : Fin 4 → ZMod 2 × ZMod 4 := ![(0, 1), (0, 2), (1, 0), (1, 1)]
  let W : Multiset (ZMod 2 × ZMod 4) := ofFn w
  have hWmin : IsMinimalZeroSum W :=
    isMinimalZeroSum_ofFn_of_forall_finset (by decide) w (by decide) (by decide)
  have hWmem : W ∈ minimalZeroSumSequences (ZMod 2 × ZMod 4) :=
    mem_minimalZeroSumSequences.mpr hWmin
  have hWcard : W.card = davenportConstant (ZMod 2 × ZMod 4) - 1 := by
    rw [davenportConstant_zmod_prod_of_dvd (by decide : 2 ∣ 4)]; simp [W]
  have hWsums : subseqSums W = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro g
    have hcov : ∀ y : ZMod 2 × ZMod 4, ∃ S : Finset (Fin 4), S.Nonempty ∧ ∑ i ∈ S, w i = y := by
      decide
    obtain ⟨S, hSne, hSsum⟩ := hcov g
    exact mem_subseqSums.mpr ⟨S.val.map w, le_ofFn_iff.mpr ⟨S, rfl⟩,
      by simpa [Finset.val_eq_zero] using hSne.ne_empty, by simpa using hSsum⟩
  refine ⟨W, hWmem, hWcard, hWsums, fun x ↦ ?_⟩
  by_cases hxW : x ∈ W
  · have hcases : x = (0, 1) ∨ x = (0, 2) ∨ x = (1, 0) ∨ x = (1, 1) := by
      simp only [W, w, mem_ofFn, Fin.exists_fin_succ, Fin.isValue] at hxW
      rcases hxW with h | h | h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr (Or.inl h.symm))
      · exact Or.inr (Or.inr (Or.inr h.symm))
      · exact Fin.elim0 h.choose
    have hle_cons {m : ℕ} (u : Fin m → ZMod 2 × ZMod 4) (f : Fin m ↪ Fin 5)
        (hf : ∀ i, (Fin.cons x w : Fin 5 → ZMod 2 × ZMod 4) (f i) = u i) :
        ofFn u ≤ x ::ₘ W := by
      have htl : ((Fin.cons x w : Fin 5 → ZMod 2 × ZMod 4) ∘ Fin.succ) = w :=
        funext fun j ↦ by simp
      have hw' : ofFn (Fin.cons x w : Fin 5 → ZMod 2 × ZMod 4) = x ::ₘ W := by
        rw [ofFn_succ, Fin.cons_zero, htl]
      exact hw' ▸ ofFn_le_ofFn_of_embedding f hf
    rcases hcases with rfl | rfl | rfl | rfl
    · let u : Fin 3 → ZMod 2 × ZMod 4 := ![(0, 1), (0, 1), (0, 2)]
      refine ⟨ofFn u, hle_cons u ⟨![0, 1, 2], by decide⟩ (by decide),
        isMinimalZeroSum_ofFn_of_forall_finset (by decide) u (by decide) (by decide),
        fun h ↦ by have hc := congrArg Multiset.card h; simp [u, W] at hc⟩
    · let u : Fin 2 → ZMod 2 × ZMod 4 := ![(0, 2), (0, 2)]
      refine ⟨ofFn u, hle_cons u ⟨![0, 2], by decide⟩ (by decide),
        isMinimalZeroSum_ofFn_of_forall_finset (by decide) u (by decide) (by decide),
        fun h ↦ by have hc := congrArg Multiset.card h; simp [u, W] at hc⟩
    · let u : Fin 2 → ZMod 2 × ZMod 4 := ![(1, 0), (1, 0)]
      refine ⟨ofFn u, hle_cons u ⟨![0, 3], by decide⟩ (by decide),
        isMinimalZeroSum_ofFn_of_forall_finset (by decide) u (by decide) (by decide),
        fun h ↦ by have hc := congrArg Multiset.card h; simp [u, W] at hc⟩
    · let u : Fin 3 → ZMod 2 × ZMod 4 := ![(1, 1), (1, 1), (0, 2)]
      refine ⟨ofFn u, hle_cons u ⟨![0, 4, 2], by decide⟩ (by decide),
        isMinimalZeroSum_ofFn_of_forall_finset (by decide) u (by decide) (by decide),
        fun h ↦ by have hc := congrArg Multiset.card h; simp [u, W] at hc⟩
  · exact exists_minimalZeroSum_cons_ne_of_notMem hWmem hWsums hxW

/-- $\mathcal{A}(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z})$ is not minimal with
respect to $\mathrm{D}(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}) = 5$. -/
theorem not_isMinimalDavenportSet_zmod_two_prod_zmod_four :
    ¬ IsMinimalDavenportSet (ZMod 2 × ZMod 4) (minimalZeroSumSequences (ZMod 2 × ZMod 4)) := by
  intro hmin
  obtain ⟨W, hW, hcard, hsums, hnoniso⟩ := zmod_two_prod_zmod_four_lifting_witness
  have heq := universalZeroSumInvariant_sdiff_eq_davenportConstant_of_eq_sub_one_injective
    (AddMonoidHom.id (ZMod 2 × ZMod 4)) Function.injective_id hW hcard hsums hnoniso
  simp only [AddMonoidHom.coe_id, Multiset.map_id] at heq
  exact ((isMinimalDavenportSet_minimalZeroSumSequences_iff_forall_diff_singleton _).mp
    hmin W hW) heq

/-- Explicit Lemma 3.4 witness $W \in \mathcal{A}(\mathbb{Z}/5\mathbb{Z} \times
\mathbb{Z}/5\mathbb{Z})$ of length $\mathrm{D}(\mathbb{Z}/5\mathbb{Z} \times
\mathbb{Z}/5\mathbb{Z}) - 1 = 8$ with $\Sigma(W) = \mathbb{Z}/5\mathbb{Z} \times
\mathbb{Z}/5\mathbb{Z}$ and non-isolatability on single-term extensions. -/
theorem zmod_five_prod_zmod_five_lifting_witness :
    ∃ W ∈ minimalZeroSumSequences (ZMod 5 × ZMod 5),
      W.card = davenportConstant (ZMod 5 × ZMod 5) - 1 ∧
      subseqSums W = Set.univ ∧
      ∀ x : ZMod 5 × ZMod 5, ∃ U ≤ x ::ₘ W, IsMinimalZeroSum U ∧ U ≠ W := by
  let w : Fin 8 → ZMod 5 × ZMod 5 :=
    ![(1, 3), (1, 4), (3, 4), (4, 0), (4, 0), (4, 0), (4, 0), (4, 4)]
  let W : Multiset (ZMod 5 × ZMod 5) := ofFn w
  have hsnd_min : ∀ S : Finset (Fin 4), S.Nonempty →
      ∑ i ∈ S, (![3, 4, 4, 4] : Fin 4 → ZMod 5) i = 0 → S = Finset.univ := by decide
  have hWmin : IsMinimalZeroSum W := by
    refine isMinimalZeroSum_iff.mpr ⟨fun h0 ↦ by
      have hc := congrArg Multiset.card h0; simp [W] at hc, by rw [sum_ofFn]; decide,
      fun U hU hUne hUsum ↦ ?_⟩
    obtain ⟨S, rfl⟩ := le_ofFn_iff.mp hU
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using hUne)
    let j4 : Fin 4 → Fin 8 := ![0, 1, 2, 7]
    let S₂ : Finset (Fin 4) := Finset.univ.filter fun k : Fin 4 ↦ j4 k ∈ S
    have hS₂sum : ∑ k ∈ S₂, (![3, 4, 4, 4] : Fin 4 → ZMod 5) k = 0 := by
      have hsnd : ∑ i ∈ S, (w i).2 = 0 := by simpa [Prod.snd_sum] using congrArg Prod.snd hUsum
      have hsplit : ∑ i ∈ S, (w i).2 = ∑ k ∈ S₂, (![3, 4, 4, 4] : Fin 4 → ZMod 5) k := by
        have hinj : Function.Injective j4 := by decide
        have himg : S₂.image j4 = S.filter (fun i : Fin 8 ↦ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 7) := by
          ext i; simp only [S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨k, hk, heq⟩ ↦ ⟨heq ▸ hk, ?_⟩, fun ⟨hiS, hi⟩ ↦ ?_⟩
          · fin_cases k <;> simp [j4, ← heq]
          · rcases hi with rfl | rfl | rfl | rfl
            · exact ⟨0, hiS, rfl⟩
            · exact ⟨1, hiS, rfl⟩
            · exact ⟨2, hiS, rfl⟩
            · exact ⟨3, hiS, rfl⟩
        have hzero : ∀ i ∈ S, i ∉ S₂.image j4 → (w i).2 = 0 := fun i hiS hni ↦ by
          rw [himg, Finset.mem_filter, not_and] at hni
          have hi' := hni hiS
          fin_cases i <;> simp_all [w]
        rw [← Finset.sum_subset (by rw [himg]; exact Finset.filter_subset _ _) hzero,
          Finset.sum_image (fun a _ b _ h ↦ hinj h)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        fin_cases k <;> rfl
      rw [← hsplit, hsnd]
    by_cases hS₂ne : S₂.Nonempty
    · have hS₂univ : S₂ = Finset.univ := hsnd_min S₂ hS₂ne hS₂sum
      have h0127 : ({0, 1, 2, 7} : Finset (Fin 8)) ⊆ S := fun i hi ↦ by
        have hmem : ∀ k : Fin 4, j4 k ∈ S := fun k ↦ by
          have hk : k ∈ S₂ := hS₂univ ▸ Finset.mem_univ k
          exact (Finset.mem_filter.mp hk).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact hmem 0
        · exact hmem 1
        · exact hmem 2
        · exact hmem 3
      let T := S \ ({0, 1, 2, 7} : Finset (Fin 8))
      have hTsub : T ⊆ ({3, 4, 5, 6} : Finset (Fin 8)) := fun i _ ↦ by
        fin_cases i <;> simp_all [T]
      have hfst : ∑ i ∈ S, (w i).1 = 0 := by simpa [Prod.fst_sum] using congrArg Prod.fst hUsum
      have hsplit1 : ∑ i ∈ S, (w i).1 =
          (∑ i ∈ ({0, 1, 2, 7} : Finset (Fin 8)), (w i).1) + ∑ i ∈ T, (w i).1 := by
        rw [← Finset.sum_sdiff h0127]; ring
      have hbase : ∑ i ∈ ({0, 1, 2, 7} : Finset (Fin 8)), (w i).1 = (4 : ZMod 5) := by decide
      have hTw : ∀ i ∈ T, (w i).1 = 4 := fun i hi ↦ by
        have := hTsub hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl | rfl <;> rfl
      have hadd : (4 : ZMod 5) + ∑ i ∈ T, (w i).1 = 0 := by rw [← hbase, ← hsplit1, hfst]
      have h41 : (4 : ZMod 5) + 1 = 0 := by decide
      have hsumT : ∑ i ∈ T, (w i).1 = 1 := by
        calc ∑ i ∈ T, (w i).1 = (1 + 4) + ∑ i ∈ T, (w i).1 := by
              rw [add_comm 1 4, h41, zero_add]
          _ = 1 + ((4 : ZMod 5) + ∑ i ∈ T, (w i).1) := by ring
          _ = 1 := by rw [hadd, add_zero]
      have hTcard4 : T.card = 4 := by
        have hTle : T.card ≤ 4 := (Finset.card_le_card hTsub).trans (by decide)
        have hTc : (T.card : ZMod 5) * 4 = 1 := by
          simpa [Finset.sum_const, nsmul_eq_mul, Finset.sum_congr rfl hTw] using hsumT
        rcases (by omega : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 ∨ T.card = 3 ∨ T.card = 4) with
          h | h | h | h | h
        · rw [h] at hTc; exact absurd hTc (by decide)
        · rw [h] at hTc; exact absurd hTc (by decide)
        · rw [h] at hTc; exact absurd hTc (by decide)
        · rw [h] at hTc; exact absurd hTc (by decide)
        · exact h
      have hTeq : T = {3, 4, 5, 6} :=
        Finset.eq_of_subset_of_card_le hTsub (by rw [hTcard4]; decide)
      have hSuniv : S = Finset.univ := by
        have := Finset.sdiff_union_of_subset h0127
        rw [← this, show S \ {0, 1, 2, 7} = T from rfl, hTeq]
        decide
      rw [hSuniv]; exact (ofFn_eq_univ_val_map w).symm
    · exfalso
      have hSsub : S ⊆ ({3, 4, 5, 6} : Finset (Fin 8)) := fun i hiS ↦ by
        fin_cases i
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (0 : Fin 4), hiS⟩)
            (Finset.not_nonempty_iff_eq_empty.mp hS₂ne ▸ Finset.notMem_empty _)
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (1 : Fin 4), hiS⟩)
            (Finset.not_nonempty_iff_eq_empty.mp hS₂ne ▸ Finset.notMem_empty _)
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (2 : Fin 4), hiS⟩)
            (Finset.not_nonempty_iff_eq_empty.mp hS₂ne ▸ Finset.notMem_empty _)
        · simp
        · simp
        · simp
        · simp
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (3 : Fin 4), hiS⟩)
            (Finset.not_nonempty_iff_eq_empty.mp hS₂ne ▸ Finset.notMem_empty _)
      have hSw : ∀ i ∈ S, (w i).1 = 4 := fun i hi ↦ by
        have := hSsub hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl | rfl <;> rfl
      have hfst : ∑ i ∈ S, (w i).1 = 0 := by simpa [Prod.fst_sum] using congrArg Prod.fst hUsum
      have hSc : (S.card : ZMod 5) * 4 = 0 := by
        simpa [Finset.sum_const, nsmul_eq_mul, Finset.sum_congr rfl hSw] using hfst
      have hS1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
      have hS4 : S.card ≤ 4 := (Finset.card_le_card hSsub).trans (by decide)
      rcases (by omega : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4) with
        h | h | h | h <;> (rw [h] at hSc; exact absurd hSc (by decide))
  have hWmem : W ∈ minimalZeroSumSequences (ZMod 5 × ZMod 5) :=
    mem_minimalZeroSumSequences.mpr hWmin
  have hWcard : W.card = davenportConstant (ZMod 5 × ZMod 5) - 1 := by
    rw [davenportConstant_zmod_prod_of_dvd (by decide : 5 ∣ 5)]; simp [W]
  have hWsums : subseqSums W = Set.univ := by
    have hcov_a : ∀ a : ZMod 5, a ≠ 0 →
        ∃ S : Finset (Fin 4), S.Nonempty ∧ ∑ _ ∈ S, (4 : ZMod 5) = a := by decide
    have hcov_b : ∀ b : ZMod 5, b ≠ 0 →
        ∃ S : Finset (Fin 4), S.Nonempty ∧ ∑ i ∈ S, (![3, 4, 4, 4] : Fin 4 → ZMod 5) i = b := by
      decide
    let j4 : Fin 4 ↪ Fin 8 := ⟨![0, 1, 2, 7], by decide⟩
    let k4 : Fin 4 ↪ Fin 8 := ⟨![3, 4, 5, 6], by decide⟩
    have hdisj : Disjoint (Finset.univ.map j4) (Finset.univ.map k4) := by decide
    rw [Set.eq_univ_iff_forall]
    rintro ⟨a, b⟩
    by_cases hb : b = 0
    · subst hb
      by_cases ha : a = 0
      · subst ha; exact mem_subseqSums.mpr ⟨W, le_rfl, hWmin.ne_zero, hWmin.sum_eq_zero⟩
      · obtain ⟨S, hSne, hSsum⟩ := hcov_a a ha
        let T := S.map k4
        have hTne : T.Nonempty := Finset.map_nonempty.mpr hSne
        have hTsum : ∑ i ∈ T, w i = (a, 0) := by
          rw [Finset.sum_map]
          have hkw : ∀ t : Fin 4, w (k4 t) = (4, 0) := fun t ↦ by fin_cases t <;> rfl
          simp_rw [hkw]; exact Prod.ext (by simpa using hSsum) (by simp)
        exact mem_subseqSums.mpr ⟨T.val.map w, le_ofFn_iff.mpr ⟨T, rfl⟩,
          by simpa [Finset.val_eq_zero] using hTne.ne_empty, hTsum⟩
    · obtain ⟨S₂, hS₂ne, hS₂sum⟩ := hcov_b b hb
      let A := S₂.map j4
      have hAne : A.Nonempty := Finset.map_nonempty.mpr hS₂ne
      have hAsnd : (∑ i ∈ A, w i).2 = b := by
        rw [Prod.snd_sum, Finset.sum_map]
        have hjw : ∀ t : Fin 4, (w (j4 t)).2 = (![3, 4, 4, 4] : Fin 4 → ZMod 5) t := fun t ↦ by
          fin_cases t <;> rfl
        simpa [hjw] using hS₂sum
      set x := (∑ i ∈ A, w i).1
      by_cases hxa : a - x = 0
      · have hax : x = a := (sub_eq_zero.mp hxa).symm
        exact mem_subseqSums.mpr ⟨A.val.map w, le_ofFn_iff.mpr ⟨A, rfl⟩,
          by simpa [Finset.val_eq_zero] using hAne.ne_empty, Prod.ext hax hAsnd⟩
      · obtain ⟨S₁, _, hS₁sum⟩ := hcov_a (a - x) hxa
        let B := S₁.map k4
        have hAsub : A ⊆ Finset.univ.map j4 := fun i hi ↦ by
          obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hi
          exact Finset.mem_map_of_mem j4 (Finset.mem_univ t)
        have hBsub : B ⊆ Finset.univ.map k4 := fun i hi ↦ by
          obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hi
          exact Finset.mem_map_of_mem k4 (Finset.mem_univ t)
        have hdisjAB : Disjoint A B := hdisj.mono hAsub hBsub
        have hBsum : ∑ i ∈ B, w i = (a - x, 0) := by
          rw [Finset.sum_map]
          have hkw : ∀ t : Fin 4, w (k4 t) = (4, 0) := fun t ↦ by fin_cases t <;> rfl
          simp_rw [hkw]; exact Prod.ext (by simpa using hS₁sum) (by simp)
        let C := A ∪ B
        have hCne : C.Nonempty := hAne.mono Finset.subset_union_left
        have hABsum : ∑ i ∈ C, w i = (a, b) := by
          rw [Finset.sum_union hdisjAB, hBsum]
          exact Prod.ext (by dsimp [x]; ring) (by simpa using hAsnd)
        exact mem_subseqSums.mpr ⟨C.val.map w, le_ofFn_iff.mpr ⟨C, rfl⟩,
          by simpa [Finset.val_eq_zero] using hCne.ne_empty, hABsum⟩
  refine ⟨W, hWmem, hWcard, hWsums, fun x ↦ ?_⟩
  by_cases hxW : x ∈ W
  · have hcases : x = (1, 3) ∨ x = (1, 4) ∨ x = (3, 4) ∨ x = (4, 0) ∨ x = (4, 4) := by
      simp only [W, w, mem_ofFn, Fin.exists_fin_succ, Fin.isValue] at hxW
      rcases hxW with h | h | h | h | h | h | h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr (Or.inl h.symm))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h.symm)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h.symm)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h.symm)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h.symm)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h.symm)))
      · exact Fin.elim0 h.choose
    have hle_cons {m : ℕ} (u : Fin m → ZMod 5 × ZMod 5) (f : Fin m ↪ Fin 9)
        (hf : ∀ i, (Fin.cons x w : Fin 9 → ZMod 5 × ZMod 5) (f i) = u i) :
        ofFn u ≤ x ::ₘ W := by
      have htl : ((Fin.cons x w : Fin 9 → ZMod 5 × ZMod 5) ∘ Fin.succ) = w :=
        funext fun j ↦ by simp
      have hw' : ofFn (Fin.cons x w : Fin 9 → ZMod 5 × ZMod 5) = x ::ₘ W := by
        rw [ofFn_succ, Fin.cons_zero, htl]
      exact hw' ▸ ofFn_le_ofFn_of_embedding f hf
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · let u : Fin 3 → ZMod 5 × ZMod 5 := ![(1, 3), (1, 3), (3, 4)]
      refine ⟨ofFn u, hle_cons u ⟨![0, 1, 3], by decide⟩ (by decide),
        isMinimalZeroSum_ofFn_of_forall_finset (by decide) u (by decide) (by decide),
        fun h ↦ by have hc := congrArg Multiset.card h; simp [u, W] at hc⟩
    · let u : Fin 5 → ZMod 5 × ZMod 5 := ![(1, 4), (1, 4), (1, 3), (3, 4), (4, 0)]
      refine ⟨ofFn u, hle_cons u ⟨![0, 2, 1, 3, 4], by decide⟩ (by decide),
        isMinimalZeroSum_ofFn_of_forall_finset (by decide) u (by decide) (by decide),
        fun h ↦ by have hc := congrArg Multiset.card h; simp [u, W] at hc⟩
    · let u : Fin 5 → ZMod 5 × ZMod 5 := ![(3, 4), (3, 4), (1, 3), (4, 4), (4, 0)]
      refine ⟨ofFn u, hle_cons u ⟨![0, 3, 1, 8, 4], by decide⟩ (by decide),
        isMinimalZeroSum_ofFn_of_forall_finset (by decide) u (by decide) (by decide),
        fun h ↦ by have hc := congrArg Multiset.card h; simp [u, W] at hc⟩
    · let u : Fin 5 → ZMod 5 × ZMod 5 := ![(4, 0), (4, 0), (4, 0), (4, 0), (4, 0)]
      refine ⟨ofFn u, hle_cons u ⟨![0, 4, 5, 6, 7], by decide⟩ (by decide),
        isMinimalZeroSum_ofFn_of_forall_finset (by decide) u (by decide) (by decide),
        fun h ↦ by have hc := congrArg Multiset.card h; simp [u, W] at hc⟩
    · let u : Fin 4 → ZMod 5 × ZMod 5 := ![(4, 4), (4, 4), (1, 3), (1, 4)]
      refine ⟨ofFn u, hle_cons u ⟨![0, 8, 1, 2], by decide⟩ (by decide),
        isMinimalZeroSum_ofFn_of_forall_finset (by decide) u (by decide) (by decide),
        fun h ↦ by have hc := congrArg Multiset.card h; simp [u, W] at hc⟩
  · exact exists_minimalZeroSum_cons_ne_of_notMem hWmem hWsums hxW

/-- $\mathcal{A}(\mathbb{Z}/5\mathbb{Z} \times \mathbb{Z}/5\mathbb{Z})$ is not minimal with
respect to $\mathrm{D}(\mathbb{Z}/5\mathbb{Z} \times \mathbb{Z}/5\mathbb{Z}) = 9$. -/
theorem not_isMinimalDavenportSet_zmod_five_prod_zmod_five :
    ¬ IsMinimalDavenportSet (ZMod 5 × ZMod 5) (minimalZeroSumSequences (ZMod 5 × ZMod 5)) := by
  intro hmin
  obtain ⟨W, hW, hcard, hsums, hnoniso⟩ := zmod_five_prod_zmod_five_lifting_witness
  have heq := universalZeroSumInvariant_sdiff_eq_davenportConstant_of_eq_sub_one_injective
    (AddMonoidHom.id (ZMod 5 × ZMod 5)) Function.injective_id hW hcard hsums hnoniso
  simp only [AddMonoidHom.coe_id, Multiset.map_id] at heq
  exact ((isMinimalDavenportSet_minimalZeroSumSequences_iff_forall_diff_singleton _).mp
    hmin W hW) heq

end RankTwoNegative

end Papers.arxiv_2607_02132
