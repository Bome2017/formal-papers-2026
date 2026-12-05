module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin N. Huxley, Matthew C. Lettington,
   Karl Michael Schmidt, "On Divisor Function Polynomials and Dirichlet Series",
   arXiv:2610.13864 (v1), https://arxiv.org/abs/2610.13864. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13864.BlockFactorizations

import PaperLib.Combinatorics.Enumerative.Twelvefold

/-!
# Adjacent Surjections and Hylock's Sum-System Counting Formula

This module enumerates adjacent-distinct maps and surjections via inclusion–exclusion and proves
Hylock's positive non-trivial divisor formula for $\mathcal{N}_m(n)$ together with the $(m, n) =
(2, 6)$ separation between unconstrained and non-trivial sum systems, from Martin N. Huxley,
Matthew C. Lettington, and Karl Michael Schmidt, *On Divisor Function Polynomials and Dirichlet
Series* (`arXiv:2610.13864v1`), under standard Lean axioms.

## Main declarations

* `factorial_mul_stirlingSecond_eq_sum`, `factorial_mul_stirlingSecond_le_pow`: Comtet's
  alternating binomial formula and surjection upper bound for $m!\,S(L, m)$.
* `card_adjacentMaps`, `card_adjacentSurjections`: exact counts $m (m - 1)^{L - 1}$ and
  $m!\,S(L - 1, m - 1)$.
* `sumSystemCount`, `sumSystemCount_apply_eq_sum_nonTrivialDivisor`: the arithmetic function
  $\mathcal{N}_m$ and Hylock's formula
  $\mathcal{N}_m(n) = \sum_{L=1}^{\Omega(n)} m!\,S(L - 1, m - 1)\,c_L(n)$.
* `sumSystemCount_two_six`, `card_unconstrainedSumSystems_two_six`,
  `card_unconstrainedSumSystems_two_six_ne`: $(m, n) = (2, 6)$ comparison (`4` vs. `6`).

## Source correspondence

* `DIVGEN_AAS.tex` (`arXiv:2610.13864v1`), Section 1 and Section 5
  (`\label{sec:DN}`):
  * Section 1 ($m$-part sum systems): `card_adjacentMaps`, `card_adjacentSurjections`,
    `sumSystemCount`, `sumSystemCount_two_six`, `card_unconstrainedSumSystems_two_six`,
    `card_unconstrainedSumSystems_two_six_ne`.
  * Section 5 (`\eqref{eq:Hylock}` and proof of Theorem 5.1 / Theorem 5.3):
    `factorial_mul_stirlingSecond_eq_sum`, `factorial_mul_stirlingSecond_le_pow`,
    `sumSystemCount_apply_eq_sum_nonTrivialDivisor`.
-/

public section

namespace Papers.arxiv_2610_13864

open ArithmeticFunction Finset Nat
open scoped Pointwise

/-! ### Stirling identities and enumeration of adjacent maps and surjections -/

section StirlingAndAdjacentCounts

/-- Comtet's alternating binomial sum formula:
$m!\,S(L, m) = \sum_{k=0}^m (-1)^{m - k} \binom{m}{k} k^L$ for all $L, m \in \mathbb{N}$. -/
theorem factorial_mul_stirlingSecond_eq_sum (L m : ℕ) :
    (m.factorial * L.stirlingSecond m : ℤ) =
      ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (m.choose k : ℤ) * (k : ℤ) ^ L := by
  simpa only [Nat.cast_mul] using Nat.factorial_mul_stirlingSecond_eq_alternating_sum L m

/-- Surjection upper bound $m!\,S(L, m) \le m^L$ for all $L, m \in \mathbb{N}$. -/
theorem factorial_mul_stirlingSecond_le_pow (L m : ℕ) :
    m.factorial * L.stirlingSecond m ≤ m ^ L := by
  simpa [Finset.card_filter_surjective] using
    Finset.card_le_card (Finset.filter_subset Function.Surjective
      (Finset.univ : Finset (Fin L → Fin m)))

private def stepToAdjacent :
    ∀ {L m : ℕ}, Fin (m + 1) → (Fin L → Fin m) → (Fin (L + 1) → Fin (m + 1))
  | 0, _, c, _ => fun _ ↦ c
  | _ + 1, _, c, d => Fin.cons c (stepToAdjacent (c.succAbove (d 0)) (Fin.tail d))

private def indexOfNe {m : ℕ} (a b : Fin (m + 1)) (hab : a ≠ b) : Fin m :=
  if h : b < a then ⟨b.1, lt_of_lt_of_le h (Nat.le_of_lt_succ a.2)⟩
  else
    have hlt : a.1 < b.1 := lt_of_le_of_ne (not_lt.mp h) (Fin.val_ne_of_ne hab)
    ⟨b.1 - 1, by omega⟩

private lemma succAbove_indexOfNe {m : ℕ} (a b : Fin (m + 1)) (hab : a ≠ b) :
    a.succAbove (indexOfNe a b hab) = b := by
  dsimp only [indexOfNe]
  split_ifs with h
  · apply Fin.ext
    rw [Fin.succAbove_of_castSucc_lt a _ (show (⟨b.1, _⟩ : Fin m).castSucc < a from h)]
    rfl
  · apply Fin.ext
    have hlt : a.1 < b.1 := lt_of_le_of_ne (not_lt.mp h) (Fin.val_ne_of_ne hab)
    rw [Fin.succAbove_of_le_castSucc]
    · simp only [Fin.val_succ]; omega
    · simp only [Fin.le_def, Fin.val_castSucc]; omega

private lemma stepToAdjacent_zero {L m : ℕ} (c : Fin (m + 1)) (d : Fin L → Fin m) :
    stepToAdjacent c d 0 = c := by cases L <;> rfl

private lemma stepToAdjacent_mem_adjacentMaps {L m : ℕ} (c : Fin (m + 1)) (d : Fin L → Fin m) :
    stepToAdjacent c d ∈ adjacentMaps (L + 1) (m + 1) := by
  rw [mem_adjacentMaps_iff]
  induction L generalizing c with
  | zero => intro r hr; omega
  | succ L ih =>
    intro r hr
    rcases eq_or_ne r 0 with rfl | hr0
    · change c ≠ stepToAdjacent (c.succAbove (d 0)) (Fin.tail d) 0
      rw [stepToAdjacent_zero]; exact (Fin.succAbove_ne c (d 0)).symm
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      exact ih (c.succAbove (d 0)) (Fin.tail d) r' (by omega)

private lemma stepToAdjacent_inj {L m : ℕ} {c₁ c₂ : Fin (m + 1)} {d₁ d₂ : Fin L → Fin m}
    (heq : stepToAdjacent c₁ d₁ = stepToAdjacent c₂ d₂) : c₁ = c₂ ∧ d₁ = d₂ := by
  induction L generalizing c₁ c₂ with
  | zero => exact ⟨congrFun heq 0, funext fun r ↦ r.elim0⟩
  | succ L ih =>
    have hc : c₁ = c₂ := by
      have h0 := congrFun heq 0; rwa [stepToAdjacent_zero, stepToAdjacent_zero] at h0
    subst hc
    obtain ⟨hsucc, hd_tail⟩ := ih (funext fun r ↦ congrFun heq r.succ)
    refine ⟨rfl, funext fun r ↦ ?_⟩
    cases r using Fin.cases with
    | zero => exact c₁.succAbove_right_injective hsucc
    | succ r' => exact congrFun hd_tail r'

private lemma stepToAdjacent_surj {L m : ℕ} (u : Fin (L + 1) → Fin (m + 1))
    (hu : u ∈ adjacentMaps (L + 1) (m + 1)) :
    ∃ (c : Fin (m + 1)) (d : Fin L → Fin m), stepToAdjacent c d = u := by
  induction L with
  | zero => exact ⟨u 0, Fin.elim0, by ext r; fin_cases r; rfl⟩
  | succ L ih =>
    have h01 : u 0 ≠ u 1 := (mem_adjacentMaps_iff.mp hu) 0 (by omega)
    obtain ⟨c', d', hd'⟩ := ih (Fin.tail u)
      (mem_adjacentMaps_iff.mpr fun r hr ↦ (mem_adjacentMaps_iff.mp hu) (r + 1) (by omega))
    have hc' : c' = u 1 := by have h0 := congrFun hd' 0; rwa [stepToAdjacent_zero] at h0
    subst hc'
    let d0 : Fin m := indexOfNe (u 0) (u 1) h01
    let d : Fin (L + 1) → Fin m := Fin.cons d0 d'
    refine ⟨u 0, d, ?_⟩
    dsimp only [stepToAdjacent]
    have hd0 : d 0 = d0 := by rfl
    have htl : Fin.tail d = d' := funext fun _ ↦ rfl
    rw [hd0, succAbove_indexOfNe (u 0) (u 1) h01, htl, hd']
    ext r; cases r using Fin.cases <;> rfl

/-- For $L \ge 1$ and $m \ge 1$, the number of adjacent-distinct maps
$u : \mathrm{Fin}\,L \to \mathrm{Fin}\,m$ equals $m (m - 1)^{L - 1}$. -/
theorem card_adjacentMaps {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m) :
    #(adjacentMaps L m) = m * (m - 1) ^ (L - 1) := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le' hL
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  rw [show (m' + 1) * m' ^ L' =
    #(Finset.univ : Finset (Fin (m' + 1) × (Fin L' → Fin m'))) by simp]
  symm
  exact Finset.card_bij (fun p _ ↦ stepToAdjacent p.1 p.2)
    (fun p _ ↦ stepToAdjacent_mem_adjacentMaps p.1 p.2)
    (fun p₁ _ p₂ _ heq ↦ Prod.ext (stepToAdjacent_inj heq).1 (stepToAdjacent_inj heq).2)
    (fun u hu ↦ let ⟨c, d, hcd⟩ := stepToAdjacent_surj u hu; ⟨(c, d), Finset.mem_univ _, hcd⟩)

private lemma card_adjacentMaps_filter_range_sub {L m : ℕ} (hL : 1 ≤ L) (S : Finset (Fin m)) :
    #((adjacentMaps L m).filter (fun u ↦ ∀ r, u r ∈ S)) = #S * (#S - 1) ^ (L - 1) := by
  rcases eq_or_ne #S 0 with hS0 | hSne
  · rw [hS0, zero_mul, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun u _ hall ↦ Finset.notMem_empty _ (Finset.card_eq_zero.mp hS0 ▸ hall ⟨0, by omega⟩)
  · let e : S ≃ Fin #S := S.equivFin
    rw [← card_adjacentMaps hL (Nat.one_le_iff_ne_zero.mpr hSne)]
    symm
    refine Finset.card_bij (fun v _ r ↦ (e.symm (v r)).1) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter, mem_adjacentMaps_iff]; rw [mem_adjacentMaps_iff] at hv
      exact ⟨fun r hr hEq ↦ hv r hr (e.symm.injective (Subtype.ext hEq)),
        fun r ↦ (e.symm (v r)).2⟩
    · exact fun v₁ _ v₂ _ heq ↦ funext fun r ↦
        e.symm.injective (Subtype.ext (congrFun heq r))
    · intro u hu
      rw [Finset.mem_filter, mem_adjacentMaps_iff] at hu
      refine ⟨fun r ↦ e ⟨u r, hu.2 r⟩, ?_, funext fun _ ↦ by simp⟩
      exact mem_adjacentMaps_iff.mpr fun r hr hEq ↦
        hu.1 r hr (congrArg Subtype.val (e.injective hEq))

/-- For $L \ge 1$ and $m \ge 1$, the number of surjective adjacent-distinct maps
$u : \mathrm{Fin}\,L \to \mathrm{Fin}\,m$ equals $m!\,S(L - 1, m - 1)$. -/
theorem card_adjacentSurjections {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m) :
    #(adjacentSurjections L m) = m.factorial * (L - 1).stirlingSecond (m - 1) := by
  suffices hZ : (#(adjacentSurjections L m) : ℤ) =
      (m.factorial * (L - 1).stirlingSecond (m - 1) : ℤ) from Nat.cast_injective hZ
  let U := adjacentMaps L m
  have hIE : (#(adjacentSurjections L m) : ℤ) =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
        (-1 : ℤ) ^ (m - #S) * (#(U.filter (fun u ↦ ∀ r, u r ∈ S)) : ℤ) := by
    have hswap : ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
          (-1 : ℤ) ^ (m - #S) * (#(U.filter (fun u ↦ ∀ r, u r ∈ S)) : ℤ) =
        ∑ u ∈ U, ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
          if ∀ r, u r ∈ S then (-1 : ℤ) ^ (m - #S) else 0 := by
      simp_rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [hswap]
    have hinner : ∀ u ∈ U,
        (∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
          if ∀ r, u r ∈ S then (-1 : ℤ) ^ (m - #S) else 0) =
        if Function.Surjective u then 1 else 0 := by
      intro u _
      let Im : Finset (Fin m) := Finset.univ.image u
      simp_rw [show ∀ S : Finset (Fin m), (∀ r, u r ∈ S) ↔ Im ⊆ S from
        fun S ↦ by simp [Im, Finset.image_subset_iff]]
      let complIm : Finset (Fin m) := Finset.univ \ Im
      have hdisj : Disjoint Im complIm := Finset.disjoint_sdiff
      have hcard_compl : #complIm = m - #Im := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hbij_pow :
          (∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
            if Im ⊆ S then (-1 : ℤ) ^ (m - #S) else 0) =
          ∑ T ∈ complIm.powerset, (-1 : ℤ) ^ (#complIm - #T) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun S _ ↦ S \ Im) ?_ ?_ ?_ ?_
        · exact fun S _ ↦ Finset.mem_powerset.mpr fun y hy ↦
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, (Finset.mem_sdiff.mp hy).2⟩
        · exact fun S₁ hS₁ S₂ hS₂ heq ↦ by
            rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS₁).2, heq,
              Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS₂).2]
        · exact fun T hT ↦ ⟨Im ∪ T,
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
              Finset.subset_union_left⟩,
            Finset.union_sdiff_cancel_left (hdisj.mono_right (Finset.mem_powerset.mp hT))⟩
        · intro S hS
          have hsub : Im ⊆ S := (Finset.mem_filter.mp hS).2
          have hcS : #S = #Im + #(S \ Im) := by
            rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
              Finset.union_sdiff_of_subset hsub]
          have hIm_le : #Im ≤ m := by simpa using Finset.card_le_univ Im
          have hS_le : #S ≤ m := by simpa using Finset.card_le_univ S
          rw [hcard_compl, hcS]; congr 1; omega
      rw [hbij_pow, Finset.sum_powerset_apply_card (f := fun i ↦ (-1 : ℤ) ^ (#complIm - i))]
      have hbinom : (∑ i ∈ Finset.range (#complIm + 1),
          (#complIm).choose i • (-1 : ℤ) ^ (#complIm - i)) = (1 + (-1 : ℤ)) ^ #complIm := by
        rw [add_pow (1 : ℤ) (-1 : ℤ) #complIm]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
      rw [hbinom]
      by_cases hsurj : Function.Surjective u
      · have hIm_univ : Im = Finset.univ := by
          ext j; simp only [Im, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
          exact hsurj j
        rw [ite_eq_left hsurj, show #complIm = 0 by simp [complIm, hIm_univ], pow_zero]
      · have hc_pos : #complIm ≠ 0 := by
          rw [ne_eq, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
          exact fun hsub ↦ hsurj fun j ↦ by simpa [Im] using hsub (Finset.mem_univ j)
        rw [ite_eq_right hsurj, add_neg_cancel, zero_pow hc_pos]
    rw [Finset.sum_congr rfl hinner, adjacentSurjections_def, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  rw [hIE]
  simp_rw [show U = adjacentMaps L m from rfl, card_adjacentMaps_filter_range_sub hL]
  rw [Finset.sum_powerset_apply_card
      (f := fun s ↦ (-1 : ℤ) ^ (m - s) * ((s * (s - 1) ^ (L - 1) : ℕ) : ℤ)),
    Finset.card_univ, Fintype.card_fin, Finset.sum_range_succ' _ m]
  simp only [Nat.choose_zero_right, zero_mul, Nat.cast_zero, mul_zero, one_smul, add_zero]
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  rw [show ((m' + 1).factorial * (L - 1).stirlingSecond m' : ℤ) =
      (m' + 1 : ℤ) * (m'.factorial * (L - 1).stirlingSecond m' : ℤ) by
    rw [Nat.factorial_succ]; push_cast; ring,
    factorial_mul_stirlingSecond_eq_sum (L - 1) m', Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have habsorbZ : ((m' + 1).choose (k + 1) : ℤ) * ((k : ℤ) + 1) =
      ((m' : ℤ) + 1) * (m'.choose k : ℤ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq m' k).symm
  rw [nsmul_eq_mul, Nat.succ_sub_succ_eq_sub]; push_cast
  calc ((m' + 1).choose (k + 1) : ℤ) *
        ((-1 : ℤ) ^ (m' - k) * (((k : ℤ) + 1) * (k : ℤ) ^ (L - 1)))
      = (-1 : ℤ) ^ (m' - k) * (((m' + 1).choose (k + 1) : ℤ) * ((k : ℤ) + 1)) *
          (k : ℤ) ^ (L - 1) := by ring
    _ = (-1 : ℤ) ^ (m' - k) * (((m' : ℤ) + 1) * (m'.choose k : ℤ)) *
          (k : ℤ) ^ (L - 1) := by rw [habsorbZ]
    _ = ((m' : ℤ) + 1) *
          ((-1 : ℤ) ^ (m' - k) * (m'.choose k : ℤ) * (k : ℤ) ^ (L - 1)) := by ring

end StirlingAndAdjacentCounts


/-- The arithmetic function $\mathcal{N}_m$ counting non-trivial $m$-part sum systems for $n$
(with $\mathcal{N}_m(0) = 0$). -/
def sumSystemCount (m : ℕ) : ArithmeticFunction ℕ := ⟨fun n ↦ #(sumSystems m n), by simp⟩

/-- Definitional unfolding of `sumSystemCount`. -/
theorem sumSystemCount_def (m : ℕ) :
    sumSystemCount m = ⟨fun n ↦ #(sumSystems m n), by simp⟩ := by rfl

@[simp, grind =]
theorem sumSystemCount_apply (m n : ℕ) : sumSystemCount m n = #(sumSystems m n) := by rfl

@[simp] theorem card_sumSystems_one (m : ℕ) :
    #(sumSystems m 1) = if m = 0 then 1 else 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [ite_eq_left rfl]
    have heq : sumSystems 0 1 = {Fin.elim0} := by
      ext A; rw [mem_sumSystems_iff, isSumSystem_iff, ← isUnconstrainedSumSystem_iff,
        isUnconstrainedSumSystem_one_iff]
      simp [Subsingleton.elim A (fun _ ↦ {0}),
        Subsingleton.elim (Fin.elim0 : Fin 0 → Finset ℕ) (fun _ ↦ {0})]
    rw [heq, Finset.card_singleton]
  · rw [ite_eq_right hm0, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro A hA
    rw [mem_sumSystems_iff, isSumSystem_iff, ← isUnconstrainedSumSystem_iff,
      isUnconstrainedSumSystem_one_iff] at hA
    have := hA.1 ⟨0, Nat.pos_of_ne_zero hm0⟩; rw [hA.2] at this; simp at this

/-- Evaluation of `sumSystemCount` at $n = 1$: $1$ if $m = 0$ and $0$ else. -/
theorem sumSystemCount_apply_one (m : ℕ) : sumSystemCount m 1 = if m = 0 then 1 else 0 :=
  card_sumSystems_one m

/-- **Hylock's formula**: for every integer $m \ge 1$ and every $n \in \mathbb{N}$, the number
$\mathcal{N}_m(n)$ of non-trivial $m$-part sum systems for $n$ satisfies
$\mathcal{N}_m(n) = \sum_{L=1}^{\Omega(n)} m!\,S(L - 1, m - 1)\,c_L(n)$. -/
theorem sumSystemCount_apply_eq_sum_nonTrivialDivisor {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    sumSystemCount m n =
      ∑ L ∈ Finset.Icc 1 (cardFactors n),
        m.factorial * (L - 1).stirlingSecond (m - 1) * nonTrivialDivisor L n := by
  rcases n with _ | _ | n'
  · simp
  · rw [sumSystemCount_apply_one, ite_eq_right (by omega), cardFactors_one]; simp
  · rw [sumSystemCount_apply, card_sumSystems_eq_sum_adjacentSurjections m (by omega)]
    exact Finset.sum_congr rfl fun L hL ↦ by
      rw [card_adjacentSurjections (Finset.mem_Icc.mp hL).1 hm]

private lemma squarefree_six : Squarefree (6 : ℕ) :=
  (Nat.squarefree_mul (by decide : (2 : ℕ).Coprime 3)).mpr
    ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩

private lemma cardFactors_six : cardFactors 6 = 2 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, cardFactors_mul (by decide) (by decide),
    cardFactors_apply_prime Nat.prime_two, cardFactors_apply_prime Nat.prime_three]

private lemma cardDistinctFactors_six : cardDistinctFactors 6 = 2 := by
  rw [(cardDistinctFactors_eq_cardFactors_iff_squarefree (by decide)).mpr squarefree_six,
    cardFactors_six]

/-- At $(m, n) = (2, 6)$, there are exactly $4$ non-trivial $2$-part sum systems, corresponding to
the non-trivial block factorizations of $6 = 2 \cdot 3 = 3 \cdot 2$. -/
theorem sumSystemCount_two_six : sumSystemCount 2 6 = 4 := by
  rw [sumSystemCount_apply_eq_sum_nonTrivialDivisor (by decide) 6, cardFactors_six,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    nonTrivialDivisor_apply_of_squarefree squarefree_six 1,
    nonTrivialDivisor_apply_of_squarefree squarefree_six 2, cardDistinctFactors_six]; decide


/-- At $(m, n) = (2, 6)$, there are $6$ unconstrained $2$-part sum systems: the $4$ non-trivial
sum systems together with $(\{0, 1, 2, 3, 4, 5\}, \{0\})$ and $(\{0\}, \{0, 1, 2, 3, 4, 5\})$. -/
theorem card_unconstrainedSumSystems_two_six : #(unconstrainedSumSystems 2 6) = 6 := by
  rw [card_unconstrainedSumSystems_eq_sum (by decide), cardFactors_six,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    card_adjacentMaps (by decide) (by decide), card_adjacentMaps (by decide) (by decide),
    nonTrivialDivisor_apply_of_squarefree squarefree_six 1,
    nonTrivialDivisor_apply_of_squarefree squarefree_six 2,
    cardDistinctFactors_six]; decide

/-- At $(m, n) = (2, 6)$, unconstrained Minkowski sum systems (`6`) strictly outnumber non-trivial
sum systems counted by `sumSystemCount 2 6` (`4`). -/
theorem card_unconstrainedSumSystems_two_six_ne :
    #(unconstrainedSumSystems 2 6) ≠ sumSystemCount 2 6 := by
  rw [card_unconstrainedSumSystems_two_six, sumSystemCount_two_six]; decide


end Papers.arxiv_2610_13864
