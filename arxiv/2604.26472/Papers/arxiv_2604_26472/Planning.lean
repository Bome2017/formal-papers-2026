module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Pasechnyuk-Vilensky,
   "Order-Sensitive Sequential Interventions on Ideal Lattices", arXiv:2604.26472,
   https://arxiv.org/abs/2604.26472. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26472.Causal
public import Papers.arxiv_2604_26472.Integrability

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Planning Consequences: Order-Insensitivity Bound and Dynamic Programming

This module formalizes Section 7 (`\label{sec:planning}`) and Appendix E (`\label{app:planning}`)
of Dmitry Pasechnyuk-Vilensky, *Order-Sensitive Sequential Interventions on Ideal Lattices*
(`arXiv:2604.26472`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2604.26472».relInversionCount`,
  `Papers.«arxiv-2604.26472».relInversionCount_le_choose`,
  `Papers.«arxiv-2604.26472».relInversionCount_add_one_le_length_of_isChain`,
  `Papers.«arxiv-2604.26472».inversion_bound_linearExt`: relative inversion count of two
  enumerations of an $L$-element poset, the $\binom{L}{2}$ upper bound, single-swap inversion
  variation, and adjacent-swap transformation of linear extensions within $\binom{L}{2}$ swaps.
- `Papers.«arxiv-2604.26472».minDiamondSwaps`,
  `Papers.«arxiv-2604.26472».exists_diamondSwapSeq_minDiamondSwaps`,
  `Papers.«arxiv-2604.26472».minDiamondSwaps_le_relInversionCount`,
  `Papers.«arxiv-2604.26472».minDiamondSwaps_le_choose`: minimum diamond-swap distance
  $N_{\mathrm{swap}}(\gamma, \gamma')$ between same-endpoint admissible paths, attainment, bound
  by relative inversions of the associated linear extensions, and the $\binom{|\gamma|}{2}$ bound.
- `Papers.«arxiv-2604.26472».IsDiamondSwap.isDiamondReachableWithin`,
  `Papers.«arxiv-2604.26472».DiamondSwapSeq.forall_isDiamondReachableWithin`,
  `Papers.«arxiv-2604.26472».order_insensitivity_bound_edgeField`,
  `Papers.«arxiv-2604.26472».order_insensitivity_bound`,
  `Papers.«arxiv-2604.26472».order_insensitivity_bound_of_reachableDiamond`: depth-$H$ diamond
  reachability along bounded swap sequences and the three-stage order-insensitivity bound.
- `Papers.«arxiv-2604.26472».truncatedHasseDigraph`,
  `Papers.«arxiv-2604.26472».truncatedHasseDigraph_isAcyclic`,
  `Papers.«arxiv-2604.26472».truncatedHasseDigraph_finite_and_acyclic`,
  `Papers.«arxiv-2604.26472».dpValueRem`, `Papers.«arxiv-2604.26472».dpStageValue`,
  `Papers.«arxiv-2604.26472».dpOptimalPath`, `Papers.«arxiv-2604.26472».dp_main`: depth-$H$
  truncated upward-oriented Hasse DAG, backward Bellman value recursion, optimal bounded path
  extraction, and exact dynamic-programming optimality over $\Gamma_H(I)$.
- `Papers.«arxiv-2604.26472».boolProd_planning_witness`: non-degenerate intended-domain planning
  witness on `Bool × Bool` verifying swap-distance $1$, tightness of the order-insensitivity bound,
  and exact dynamic-programming maximization.

## Source correspondence

- `nipsreal.tex`:
  - Section `\label{sec:planning}`:
    - Theorem `\label{thm:order-bound-main}`, `\label{eq:order-insensitivity-bound}`:
      `minDiamondSwaps`, `order_insensitivity_bound`,
      `order_insensitivity_bound_of_reachableDiamond`, `order_insensitivity_bound_edgeField`.
    - Theorem `\label{thm:dp-main}`, `\label{eq:dp-target}`:
      `truncatedHasseDigraph`, `truncatedHasseDigraph_finite_and_acyclic`, `dpValueRem`,
      `dpStageValue`, `dpOptimalPath`, `dp_main`.
  - Appendix `\label{app:planning}`:
    - Lemma `\label{lem:inversion-app}`: `relInversionCount`, `relInversionCount_le_choose`,
      `relInversionCount_add_one_le_length_of_isChain`, `inversion_bound_linearExt`,
      `minDiamondSwaps_le_relInversionCount`, `minDiamondSwaps_le_choose`.
    - Proof of `\label{thm:order-bound-main}`: `IsDiamondSwap.isDiamondReachableWithin`,
      `DiamondSwapSeq.forall_isDiamondReachableWithin`, `order_insensitivity_bound`.
    - Proof of `\label{thm:dp-main}`, `\label{eq:dp-recursion}`: `dpStageValue_terminal`,
      `dpStageValue_step`, `pathValuation_le_dpValueRem`, `pathValuation_dpOptimalPath`, `dp_main`.

-/

public section

namespace Papers.arxiv_2604_26472

/-! ### Relative Inversions, Adjacent-Swap Bound on Linear Extensions, and Minimum Swap Distance -/

section InversionsAndSwapDistance

/-- Relative inversion count of an enumeration `π : Fin L ≃ P` with respect to `π' : Fin L ≃ P`,
counting strict index pairs `i < j` whose images appear in reversed order under `π'`. -/
def relInversionCount {L : ℕ} {P : Type*} (π π' : Fin L ≃ P) : ℕ :=
  (Finset.univ.filter fun p : Fin L × Fin L ↦
    p.1 < p.2 ∧ π'.symm (π p.2) < π'.symm (π p.1)).card

lemma relInversionCount_def {L : ℕ} {P : Type*} (π π' : Fin L ≃ P) :
    relInversionCount π π' =
      (Finset.univ.filter fun p : Fin L × Fin L ↦
        p.1 < p.2 ∧ π'.symm (π p.2) < π'.symm (π p.1)).card := by
  rfl

/-- An enumeration has zero inversions relative to itself. -/
@[simp]
lemma relInversionCount_self {L : ℕ} {P : Type*} (π : Fin L ≃ P) :
    relInversionCount π π = 0 := by
  rw [relInversionCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨i, j⟩ _ ⟨hij, hji⟩
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hji
  exact lt_asymm hij hji

/-- Symmetry of the relative inversion count `relInversionCount π π' = relInversionCount π' π`. -/
lemma relInversionCount_symm {L : ℕ} {P : Type*} (π π' : Fin L ≃ P) :
    relInversionCount π π' = relInversionCount π' π := by
  rw [relInversionCount_def, relInversionCount_def]
  refine Finset.card_bij (fun p _ ↦ (π'.symm (π p.2), π'.symm (π p.1)))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)
  · rcases (Finset.mem_filter.mp hp).2 with ⟨hij, hji⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, ?_⟩
    simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using hij
  · rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (π.injective (π'.symm.injective h2)) (π.injective (π'.symm.injective h1))
  · rcases (Finset.mem_filter.mp hq).2 with ⟨hab, hba⟩
    refine ⟨(π.symm (π' q.2), π.symm (π' q.1)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba, ?_⟩,
      ?_⟩
    · simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using hab
    · simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply, Prod.mk.eta]

/-- The relative inversion count between any two enumerations of an `L`-element type is at most
`Nat.choose L 2`. -/
theorem relInversionCount_le_choose {L : ℕ} {P : Type*} (π π' : Fin L ≃ P) :
    relInversionCount π π' ≤ Nat.choose L 2 := by
  let S : Finset (Fin L × Fin L) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hle_S : relInversionCount π π' ≤ S.card := by
    rw [relInversionCount_def]
    exact Finset.card_le_card fun p hp ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
  have hS_le : S.card ≤ ((Finset.univ : Finset (Fin L)).powersetCard 2).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ ({p.1, p.2} : Finset (Fin L)))
      (fun p hp ↦ ?_) ?_
    · have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hp_lt.ne⟩
    · rintro ⟨p1, p2⟩ hp ⟨q1, q2⟩ hq heq
      dsimp only at heq
      have hp_lt : p1 < p2 := (Finset.mem_filter.mp hp).2
      have hq_lt : q1 < q2 := (Finset.mem_filter.mp hq).2
      have hp1 : p1 ∈ ({q1, q2} : Finset (Fin L)) := heq ▸ Finset.mem_insert_self _ _
      have hp2 : p2 ∈ ({q1, q2} : Finset (Fin L)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      rcases hp1 with rfl | rfl <;> rcases hp2 with h2 | h2
      · exact (hp_lt.ne h2.symm).elim
      · exact Prod.ext rfl h2
      · exact (lt_asymm hp_lt (h2 ▸ hq_lt)).elim
      · exact (hp_lt.ne h2.symm).elim
  have hcard : ((Finset.univ : Finset (Fin L)).powersetCard 2).card = Nat.choose L 2 := by
    rw [Finset.card_powersetCard, Finset.card_fin]
  exact hle_S.trans (hcard ▸ hS_le)

private lemma strictMono_fin_id {L : ℕ} (f : Fin L ≃ Fin L) (hf : StrictMono f) :
    ∀ i : Fin L, f i = i := by
  have hge : ∀ (g : Fin L → Fin L), StrictMono g → ∀ (k : ℕ) (hk : k < L), k ≤ (g ⟨k, hk⟩).1 := by
    intro g hg k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk0 : k < L := Nat.lt_of_succ_lt hk
      have hlt : (g ⟨k, hk0⟩).1 < (g ⟨k + 1, hk⟩).1 :=
        hg (show (⟨k, hk0⟩ : Fin L) < ⟨k + 1, hk⟩ by exact Nat.lt_succ_self k)
      have hprev := ih hk0
      omega
  have hfsymm : StrictMono f.symm := by
    intro a b hab
    by_contra hnot
    have hle : f.symm b ≤ f.symm a := le_of_not_gt hnot
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact hab.ne (f.symm.injective heq).symm
    · exact not_le_of_gt hab (by simpa using (hf hlt).le)
  intro i
  have h1 : i.1 ≤ (f i).1 := hge f hf i.1 i.isLt
  have h2 : (f i).1 ≤ (f.symm (f i)).1 := hge f.symm hfsymm (f i).1 (f i).isLt
  rw [Equiv.symm_apply_apply] at h2
  exact Fin.ext (by omega)

/-- Vanishing of `relInversionCount π π'` characterizes equality `π = π'`. -/
lemma relInversionCount_eq_zero_iff {L : ℕ} {P : Type*} (π π' : Fin L ≃ P) :
    relInversionCount π π' = 0 ↔ π = π' := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ relInversionCount_self π⟩
  rw [relInversionCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  let f : Fin L ≃ Fin L := π.trans π'.symm
  have hf : StrictMono f := by
    intro i j hij
    have hnot : ¬ f j < f i := fun hji ↦ h0 (Finset.mem_univ (i, j)) ⟨hij, hji⟩
    have hne : f i ≠ f j := fun heq ↦ hij.ne (f.injective heq)
    exact lt_of_le_of_ne (le_of_not_gt hnot) hne
  ext i
  have hfi : π'.symm (π i) = i := strictMono_fin_id f hf i
  exact π'.symm.injective (hfi.trans (Equiv.symm_apply_apply π' i).symm)

private lemma exists_adj_inversion_of_pos {L : ℕ} {P : Type*} {π π' : Fin L ≃ P}
    (hpos : 0 < relInversionCount π π') :
    ∃ (k : ℕ) (hk : k + 1 < L),
      π'.symm (π ⟨k + 1, hk⟩) < π'.symm (π ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  by_contra hno
  push Not at hno
  have hstep : ∀ (d k : ℕ) (hkd : k + d < L),
      π'.symm (π ⟨k, by omega⟩) ≤ π'.symm (π ⟨k + d, hkd⟩) := by
    intro d
    induction d with
    | zero => intro k hkd; simp
    | succ d ih =>
      intro k hkd
      exact (ih k (by omega)).trans (hno (k + d) (by omega))
  rw [relInversionCount_def, Finset.card_pos] at hpos
  obtain ⟨⟨i, j⟩, hp⟩ := hpos
  rcases (Finset.mem_filter.mp hp).2 with ⟨hij, hji⟩
  dsimp only at hij hji
  have hij_val : i.1 < j.1 := hij
  have hle := hstep (j.1 - i.1) i.1 (by omega)
  have hj_eq : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin L) = j := Fin.ext (by dsimp only; omega)
  rw [hj_eq] at hle
  exact not_le_of_gt hji hle

private lemma swap_adj_lt_of_ne {L k : ℕ} (hk : k + 1 < L) {a b : Fin L} (hab : a < b)
    (hne : (a, b) ≠ (⟨k, Nat.lt_of_succ_lt hk⟩, ⟨k + 1, hk⟩)) :
    Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ a <
      Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ b := by
  let i₀ : Fin L := ⟨k, Nat.lt_of_succ_lt hk⟩
  let i₁ : Fin L := ⟨k + 1, hk⟩
  have hab_val : a.1 < b.1 := hab
  by_cases ha0 : a = i₀
  · subst ha0
    by_cases hb1 : b = i₁
    · exact (hne (Prod.ext rfl hb1)).elim
    · have hb0 : b ≠ i₀ := hab.ne'
      have hb1_val : b.1 ≠ k + 1 := fun h ↦ hb1 (Fin.ext h)
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb0 hb1]
      exact Fin.mk_lt_mk.mpr (by dsimp [i₀] at hab_val; omega)
  · by_cases ha1 : a = i₁
    · subst ha1
      have hb0 : b ≠ i₀ := fun h ↦ by subst h; dsimp [i₀, i₁] at hab_val; omega
      have hb1 : b ≠ i₁ := hab.ne'
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb0 hb1]
      exact Fin.mk_lt_mk.mpr (by dsimp [i₁] at hab_val; omega)
    · rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1]
      by_cases hb0 : b = i₀
      · subst hb0
        rw [Equiv.swap_apply_left]
        exact Fin.mk_lt_mk.mpr (by dsimp [i₀] at hab_val; omega)
      · by_cases hb1 : b = i₁
        · subst hb1
          have ha0_val : a.1 ≠ k := fun h ↦ ha0 (Fin.ext h)
          rw [Equiv.swap_apply_right]
          exact Fin.mk_lt_mk.mpr (by dsimp [i₁] at hab_val; omega)
        · rwa [Equiv.swap_apply_of_ne_of_ne hb0 hb1]

private lemma relInversionCount_swap_adj_erase_eq {L : ℕ} {P : Type*} (π π' : Fin L ≃ P)
    {k : ℕ} (hk : k + 1 < L) :
    let i₀ : Fin L := ⟨k, Nat.lt_of_succ_lt hk⟩
    let i₁ : Fin L := ⟨k + 1, hk⟩
    let σ : Fin L ≃ Fin L := Equiv.swap i₀ i₁
    ((Finset.univ.filter fun p : Fin L × Fin L ↦
        p.1 < p.2 ∧ π'.symm ((σ.trans π) p.2) < π'.symm ((σ.trans π) p.1)).erase (i₀, i₁)).card =
      ((Finset.univ.filter fun p : Fin L × Fin L ↦
        p.1 < p.2 ∧ π'.symm (π p.2) < π'.symm (π p.1)).erase (i₀, i₁)).card := by
  intro i₀ i₁ σ
  have hi₀_lt : i₀ < i₁ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)
  refine Finset.card_bij (fun p _ ↦ (σ p.1, σ p.2))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)
  · rcases Finset.mem_erase.mp hp with ⟨hne, hp_f⟩
    rcases (Finset.mem_filter.mp hp_f).2 with ⟨hlt, hinv⟩
    have hσ_ne : (σ p.1, σ p.2) ≠ (i₀, i₁) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      have hp1 : p.1 = i₁ := by simpa [σ] using congrArg σ h1
      have hp2 : p.2 = i₀ := by simpa [σ] using congrArg σ h2
      exact lt_asymm hlt (hp1 ▸ hp2 ▸ hi₀_lt)
    refine Finset.mem_erase.mpr ⟨hσ_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      swap_adj_lt_of_ne hk hlt hne, hinv⟩⟩
  · rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (σ.injective h1) (σ.injective h2)
  · rcases Finset.mem_erase.mp hq with ⟨hne, hq_f⟩
    rcases (Finset.mem_filter.mp hq_f).2 with ⟨hlt, hinv⟩
    have hσ_ne : (σ q.1, σ q.2) ≠ (i₀, i₁) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      have hq1 : q.1 = i₁ := by simpa [σ] using congrArg σ h1
      have hq2 : q.2 = i₀ := by simpa [σ] using congrArg σ h2
      exact lt_asymm hlt (hq1 ▸ hq2 ▸ hi₀_lt)
    refine ⟨(σ q.1, σ q.2), Finset.mem_erase.mpr ⟨hσ_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      swap_adj_lt_of_ne hk hlt hne, ?_⟩⟩, ?_⟩
    · simpa [σ] using hinv
    · simp [σ]

/-- Swapping an inverted adjacent pair `(k, k + 1)` decreases `relInversionCount` by `1`. -/
lemma relInversionCount_swap_adj_of_gt {L : ℕ} {P : Type*} (π π' : Fin L ≃ P)
    {k : ℕ} (hk : k + 1 < L)
    (hgt : π'.symm (π ⟨k + 1, hk⟩) < π'.symm (π ⟨k, Nat.lt_of_succ_lt hk⟩)) :
    relInversionCount ((Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩).trans π) π' + 1 =
      relInversionCount π π' := by
  let i₀ : Fin L := ⟨k, Nat.lt_of_succ_lt hk⟩
  let i₁ : Fin L := ⟨k + 1, hk⟩
  let σ : Fin L ≃ Fin L := Equiv.swap i₀ i₁
  have hi₀_lt : i₀ < i₁ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)
  have hcard := relInversionCount_swap_adj_erase_eq π π' hk
  dsimp only at hcard
  have hmem_orig : (i₀, i₁) ∈ Finset.univ.filter (fun p : Fin L × Fin L ↦
      p.1 < p.2 ∧ π'.symm (π p.2) < π'.symm (π p.1)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_lt, hgt⟩
  have hnotmem_new : (i₀, i₁) ∉ Finset.univ.filter (fun p : Fin L × Fin L ↦
      p.1 < p.2 ∧ π'.symm ((σ.trans π) p.2) < π'.symm ((σ.trans π) p.1)) := by
    intro hm
    have hinv := (Finset.mem_filter.mp hm).2.2
    simp only [σ, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hinv
    exact lt_asymm hgt hinv
  change ((Finset.univ.filter fun p : Fin L × Fin L ↦
      p.1 < p.2 ∧ π'.symm ((σ.trans π) p.2) < π'.symm ((σ.trans π) p.1)).erase (i₀, i₁)).card =
    ((Finset.univ.filter fun p : Fin L × Fin L ↦
      p.1 < p.2 ∧ π'.symm (π p.2) < π'.symm (π p.1)).erase (i₀, i₁)).card at hcard
  rw [Finset.erase_eq_of_notMem hnotmem_new] at hcard
  rw [relInversionCount_def, relInversionCount_def]
  change ((Finset.univ.filter fun p : Fin L × Fin L ↦
      p.1 < p.2 ∧ π'.symm ((σ.trans π) p.2) < π'.symm ((σ.trans π) p.1))).card + 1 = _
  rw [hcard]
  exact Finset.card_erase_add_one hmem_orig

/-- Swapping a non-inverted adjacent pair `(k, k + 1)` increases `relInversionCount` by `1`. -/
lemma relInversionCount_swap_adj_of_lt {L : ℕ} {P : Type*} (π π' : Fin L ≃ P)
    {k : ℕ} (hk : k + 1 < L)
    (hlt : π'.symm (π ⟨k, Nat.lt_of_succ_lt hk⟩) < π'.symm (π ⟨k + 1, hk⟩)) :
    relInversionCount ((Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩).trans π) π' =
      relInversionCount π π' + 1 := by
  let i₀ : Fin L := ⟨k, Nat.lt_of_succ_lt hk⟩
  let i₁ : Fin L := ⟨k + 1, hk⟩
  let σ : Fin L ≃ Fin L := Equiv.swap i₀ i₁
  have hgt' : π'.symm ((σ.trans π) i₁) < π'.symm ((σ.trans π) i₀) := by
    simpa [σ, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] using hlt
  have hinv := relInversionCount_swap_adj_of_gt (σ.trans π) π' hk hgt'
  have hσ_invol : (Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩).trans (σ.trans π) = π := by
    ext x; simp [σ, i₀, i₁]
  rw [hσ_invol] at hinv
  exact hinv.symm

/-- Each single `IsLinearExtAdjSwap` step changes `relInversionCount · π'` by `±1`. -/
lemma IsLinearExtAdjSwap.relInversionCount_step {P : Type*} [PartialOrder P] {L : ℕ}
    {e₁ e₂ : {e : Fin L ≃ P // e.IsLinearExtension}} (h : IsLinearExtAdjSwap e₁ e₂)
    (π' : Fin L ≃ P) :
    relInversionCount e₂.1 π' + 1 = relInversionCount e₁.1 π' ∨
      relInversionCount e₂.1 π' = relInversionCount e₁.1 π' + 1 := by
  rcases (isLinearExtAdjSwap_iff e₁ e₂).mp h with ⟨k, hk, _, he₂⟩
  rw [he₂]
  have hne_idx : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin L) ≠ ⟨k + 1, hk⟩ :=
    (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)).ne
  have hne : π'.symm (e₁.1 ⟨k, Nat.lt_of_succ_lt hk⟩) ≠ π'.symm (e₁.1 ⟨k + 1, hk⟩) :=
    fun heq ↦ hne_idx (e₁.1.injective (π'.symm.injective heq))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inr (relInversionCount_swap_adj_of_lt e₁.1 π' hk hlt)
  · exact Or.inl (relInversionCount_swap_adj_of_gt e₁.1 π' hk hgt)

/-- Every adjacent-swap chain `es` of linear extensions from `e₁` to `e₂` uses at least
`relInversionCount e₁.1 e₂.1` swaps (`relInversionCount e₁.1 e₂.1 + 1 ≤ es.length`). -/
theorem relInversionCount_add_one_le_length_of_isChain {P : Type*} [PartialOrder P] {L : ℕ}
    {e₁ e₂ : {e : Fin L ≃ P // e.IsLinearExtension}}
    {es : List {e : Fin L ≃ P // e.IsLinearExtension}}
    (hhead : es.head? = some e₁) (hlast : es.getLast? = some e₂)
    (hchain : es.IsChain IsLinearExtAdjSwap) :
    relInversionCount e₁.1 e₂.1 + 1 ≤ es.length := by
  induction es generalizing e₁ with
  | nil => simp at hhead
  | cons a tl ih =>
    have ha : a = e₁ := Option.some.inj hhead
    subst ha
    cases tl with
    | nil =>
      have heq : a = e₂ := Option.some.inj hlast
      subst heq
      simp
    | cons b rest =>
      rw [List.isChain_cons_cons] at hchain
      have hih := ih rfl hlast hchain.2
      have hstep := hchain.1.relInversionCount_step e₂.1
      simp only [List.length_cons] at hih ⊢
      rcases hstep with hdec | hinc <;> omega

private lemma exists_isChain_linearExt_of_relInversionCount {P : Type*} [PartialOrder P] {L : ℕ} :
    ∀ (n : ℕ) (e₁ e₂ : {e : Fin L ≃ P // e.IsLinearExtension}),
      relInversionCount e₁.1 e₂.1 = n →
      ∃ es : List {e : Fin L ≃ P // e.IsLinearExtension},
        es.head? = some e₁ ∧
        es.getLast? = some e₂ ∧
        es.IsChain IsLinearExtAdjSwap ∧
        es.length = n + 1
  | 0, e₁, e₂, h0 => by
    have heq : e₁ = e₂ := Subtype.ext ((relInversionCount_eq_zero_iff e₁.1 e₂.1).mp h0)
    subst heq
    exact ⟨[e₁], rfl, rfl, List.isChain_singleton e₁, rfl⟩
  | n + 1, e₁, e₂, hn => by
    obtain ⟨k, hk, hgt⟩ :=
      exists_adj_inversion_of_pos (hn ▸ Nat.succ_pos n : 0 < relInversionCount e₁.1 e₂.1)
    let i₀ : Fin L := ⟨k, Nat.lt_of_succ_lt hk⟩
    let i₁ : Fin L := ⟨k + 1, hk⟩
    let σ : Fin L ≃ Fin L := Equiv.swap i₀ i₁
    have hcomp : ¬ e₁.1 i₀ ≤ e₁.1 i₁ := by
      intro hle
      have hle' : e₂.1 (e₂.1.symm (e₁.1 i₀)) ≤ e₂.1 (e₂.1.symm (e₁.1 i₁)) := by
        simpa only [Equiv.apply_symm_apply] using hle
      exact not_le_of_gt hgt (e₂.2 hle')
    let π₁ : Fin L ≃ P := σ.trans e₁.1
    have hπ₁ : π₁.IsLinearExtension := by
      intro a b hab
      have hab' : σ a ≤ σ b := e₁.2 hab
      rcases eq_or_lt_of_le hab' with heq | hlt_σ
      · exact (σ.injective heq).le
      · have hne_pair : (σ a, σ b) ≠ (i₀, i₁) := by
          intro hp
          rcases Prod.mk.inj hp with ⟨ha0, hb1⟩
          exact hcomp (ha0 ▸ hb1 ▸ hab)
        have hlt_ab : σ (σ a) < σ (σ b) := swap_adj_lt_of_ne hk hlt_σ hne_pair
        rw [Equiv.swap_apply_self, Equiv.swap_apply_self] at hlt_ab
        exact hlt_ab.le
    let e' : {e : Fin L ≃ P // e.IsLinearExtension} := ⟨π₁, hπ₁⟩
    have hswap : IsLinearExtAdjSwap e₁ e' :=
      (isLinearExtAdjSwap_iff e₁ e').mpr ⟨k, hk, hcomp, rfl⟩
    have hdec : relInversionCount e'.1 e₂.1 + 1 = relInversionCount e₁.1 e₂.1 :=
      relInversionCount_swap_adj_of_gt e₁.1 e₂.1 hk hgt
    have hn' : relInversionCount e'.1 e₂.1 = n := by omega
    obtain ⟨es', hhead', hlast', hchain', hlen'⟩ :=
      exists_isChain_linearExt_of_relInversionCount n e' e₂ hn'
    cases es' with
    | nil => simp at hhead'
    | cons c rest =>
      have hc : c = e' := Option.some.inj hhead'
      rw [hc] at hlast' hchain' hlen'
      refine ⟨e₁ :: e' :: rest, rfl, ?_, List.isChain_cons_cons.mpr ⟨hswap, hchain'⟩, ?_⟩
      · simpa using hlast'
      · simp only [List.length_cons] at hlen' ⊢
        omega

/-- Inversion bound on linear extensions: any two linear extensions `e₁, e₂` of an `L`-element
poset `P` are connected by an adjacent-swap chain of length `relInversionCount e₁.1 e₂.1 + 1`
(hence requiring `relInversionCount e₁.1 e₂.1 ≤ Nat.choose L 2` swaps). -/
theorem inversion_bound_linearExt {P : Type*} [PartialOrder P] {L : ℕ}
    (e₁ e₂ : {e : Fin L ≃ P // e.IsLinearExtension}) :
    ∃ es : List {e : Fin L ≃ P // e.IsLinearExtension},
      es.head? = some e₁ ∧
      es.getLast? = some e₂ ∧
      es.IsChain IsLinearExtAdjSwap ∧
      es.length = relInversionCount e₁.1 e₂.1 + 1 ∧
      relInversionCount e₁.1 e₂.1 ≤ Nat.choose L 2 := by
  obtain ⟨es, hhead, hlast, hchain, hlen⟩ :=
    exists_isChain_linearExt_of_relInversionCount (relInversionCount e₁.1 e₂.1) e₁ e₂ rfl
  exact ⟨es, hhead, hlast, hchain, hlen, relInversionCount_le_choose e₁.1 e₂.1⟩

/-- Minimum number $N_{\mathrm{swap}}(\gamma, \gamma')$ of elementary diamond swaps needed to
transform an admissible path `γ` into a same-endpoint admissible path `γ'`. -/
noncomputable def minDiamondSwaps {S : Type*} [PartialOrder S] [Fintype S] (τ : LinearExt S)
    {I J : LowerSet S} (γ γ' : AdmissiblePath I J) : ℕ :=
  sInf {n : ℕ | ∃ s : DiamondSwapSeq τ γ γ', s.length = n}

lemma minDiamondSwaps_def {S : Type*} [PartialOrder S] [Fintype S] (τ : LinearExt S)
    {I J : LowerSet S} (γ γ' : AdmissiblePath I J) :
    minDiamondSwaps τ γ γ' = sInf {n : ℕ | ∃ s : DiamondSwapSeq τ γ γ', s.length = n} := by
  rfl

/-- Every diamond-swap sequence from `γ` to `γ'` has length at least `minDiamondSwaps τ γ γ'`. -/
lemma minDiamondSwaps_le_length {S : Type*} [PartialOrder S] [Fintype S] {τ : LinearExt S}
    {I J : LowerSet S} {γ γ' : AdmissiblePath I J} (s : DiamondSwapSeq τ γ γ') :
    minDiamondSwaps τ γ γ' ≤ s.length := by
  rw [minDiamondSwaps_def]
  exact Nat.sInf_le ⟨s, rfl⟩

/-- Attainment of `minDiamondSwaps`: there exists a diamond-swap sequence from `γ` to `γ'` whose
length equals `minDiamondSwaps τ γ γ'`. -/
theorem exists_diamondSwapSeq_minDiamondSwaps {S : Type*} [PartialOrder S] [Fintype S]
    (τ : LinearExt S) {I J : LowerSet S} (γ γ' : AdmissiblePath I J) :
    ∃ s : DiamondSwapSeq τ γ γ', s.length = minDiamondSwaps τ γ γ' := by
  rw [minDiamondSwaps_def]
  have hne : {n : ℕ | ∃ s : DiamondSwapSeq τ γ γ', s.length = n}.Nonempty :=
    ⟨(diamondSwapSeqOfPaths τ γ γ').length, diamondSwapSeqOfPaths τ γ γ', rfl⟩
  exact Nat.sInf_mem hne

/-- Zero diamond swaps are needed from a path to itself. -/
@[simp]
lemma minDiamondSwaps_self {S : Type*} [PartialOrder S] [Fintype S] (τ : LinearExt S)
    {I J : LowerSet S} (γ : AdmissiblePath I J) :
    minDiamondSwaps τ γ γ = 0 :=
  Nat.eq_zero_of_le_zero (minDiamondSwaps_le_length (DiamondSwapSeq.nil γ))

/-- Vanishing of `minDiamondSwaps τ γ γ'` characterizes path equality `γ = γ'`. -/
lemma minDiamondSwaps_eq_zero_iff {S : Type*} [PartialOrder S] [Fintype S] (τ : LinearExt S)
    {I J : LowerSet S} (γ γ' : AdmissiblePath I J) :
    minDiamondSwaps τ γ γ' = 0 ↔ γ = γ' := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ minDiamondSwaps_self τ γ⟩
  obtain ⟨s, hs⟩ := exists_diamondSwapSeq_minDiamondSwaps τ γ γ'
  rw [h0] at hs
  cases s with
  | nil => rfl
  | cons _ _ _ rest =>
    rw [DiamondSwapSeq.cons_length] at hs
    omega

/-- Symmetry of minimum diamond-swap distance. -/
lemma minDiamondSwaps_symm {S : Type*} [PartialOrder S] [Fintype S] (τ : LinearExt S)
    {I J : LowerSet S} (γ γ' : AdmissiblePath I J) :
    minDiamondSwaps τ γ γ' = minDiamondSwaps τ γ' γ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := exists_diamondSwapSeq_minDiamondSwaps τ γ' γ
    exact (minDiamondSwaps_le_length s.symm).trans (s.symm_length.trans hs).le
  · obtain ⟨s, hs⟩ := exists_diamondSwapSeq_minDiamondSwaps τ γ γ'
    exact (minDiamondSwaps_le_length s.symm).trans (s.symm_length.trans hs).le

/-- Triangle inequality for `minDiamondSwaps`. -/
lemma minDiamondSwaps_triangle {S : Type*} [PartialOrder S] [Fintype S] (τ : LinearExt S)
    {I J : LowerSet S} (γ₁ γ₂ γ₃ : AdmissiblePath I J) :
    minDiamondSwaps τ γ₁ γ₃ ≤ minDiamondSwaps τ γ₁ γ₂ + minDiamondSwaps τ γ₂ γ₃ := by
  obtain ⟨s₁, hs₁⟩ := exists_diamondSwapSeq_minDiamondSwaps τ γ₁ γ₂
  obtain ⟨s₂, hs₂⟩ := exists_diamondSwapSeq_minDiamondSwaps τ γ₂ γ₃
  calc minDiamondSwaps τ γ₁ γ₃
      ≤ (s₁.trans s₂).length := minDiamondSwaps_le_length (s₁.trans s₂)
    _ = minDiamondSwaps τ γ₁ γ₂ + minDiamondSwaps τ γ₂ γ₃ := by
        rw [DiamondSwapSeq.trans_length, hs₁, hs₂]

private lemma exists_isDiamondSwap_of_isLinearExtAdjSwap {S : Type*} [PartialOrder S] [Fintype S]
    (τ : LinearExt S) {I J : LowerSet S} (hIJ : I ≤ J)
    {e₁ e₂ : {e : Fin (Nat.card {x : S // x ∈ J ∧ x ∉ I}) ≃ {x : S // x ∈ J ∧ x ∉ I} //
      Equiv.IsLinearExtension e}}
    (h : IsLinearExtAdjSwap e₁ e₂) :
    ∃ (d : Diamond τ) (ε : ℤ),
      IsDiamondSwap τ d ε
        ((admissiblePathEquivLinearExt I J hIJ).symm e₁)
        ((admissiblePathEquivLinearExt I J hIJ).symm e₂) := by
  let m := Nat.card {x : S // x ∈ J ∧ x ∉ I}
  let η₁ := (admissiblePathEquivLinearExt I J hIJ).symm e₁
  let η₂ := (admissiblePathEquivLinearExt I J hIJ).symm e₂
  have hact₁ : η₁.actions = (List.finRange m).map fun i ↦ (e₁.1 i).1 :=
    admissiblePathEquivLinearExt_symm_actions I J hIJ e₁
  have hact₂ : η₂.actions = (List.finRange m).map fun i ↦ (e₂.1 i).1 :=
    admissiblePathEquivLinearExt_symm_actions I J hIJ e₂
  have hlen₁ : η₁.actions.length = m := by rw [hact₁, List.length_map, List.length_finRange]
  rcases (isLinearExtAdjSwap_iff e₁ e₂).mp h with ⟨k, hk, hcomp_e, he₂⟩
  have hk₁ : k + 1 < η₁.actions.length := hlen₁ ▸ hk
  have hget_k : η₁.actions[k]'(Nat.lt_of_succ_lt hk₁) = (e₁.1 ⟨k, Nat.lt_of_succ_lt hk⟩).1 := by
    simp [hact₁]
  have hget_k1 : η₁.actions[k + 1]'hk₁ = (e₁.1 ⟨k + 1, hk⟩).1 := by
    simp [hact₁]
  have hcomp : ¬ η₁.actions[k]'(Nat.lt_of_succ_lt hk₁) ≤ η₁.actions[k + 1]'hk₁ := by
    rw [hget_k, hget_k1]
    exact hcomp_e
  have hη₂_eq : η₂ = η₁.adjacentSwap k hk₁ hcomp := by
    ext1
    rw [AdmissiblePath.adjacentSwap_actions]
    refine List.ext_getElem ?_ fun j hj₁ _ ↦ ?_
    · rw [hact₂, List.length_map, List.length_finRange, listSwapAdj_length, hlen₁]
    · have hj_m : j < m := by rw [hact₂, List.length_map, List.length_finRange] at hj₁; exact hj₁
      have hj_η₁ : j < η₁.actions.length := hlen₁ ▸ hj_m
      have lhs_eq : η₂.actions[j]'hj₁ = (e₂.1 ⟨j, hj_m⟩).1 := by simp [hact₂]
      rw [lhs_eq, he₂, Equiv.trans_apply]
      by_cases hjk : j = k
      · subst hjk
        rw [Equiv.swap_apply_left, listSwapAdj_getElem_self hk₁, hget_k1]
      · by_cases hjk1 : j = k + 1
        · subst hjk1
          rw [Equiv.swap_apply_right, listSwapAdj_getElem_succ hk₁, hget_k]
        · have hne1 : (⟨j, hj_m⟩ : Fin m) ≠ ⟨k, Nat.lt_of_succ_lt hk⟩ :=
            fun heq ↦ hjk (congrArg Fin.val heq)
          have hne2 : (⟨j, hj_m⟩ : Fin m) ≠ ⟨k + 1, hk⟩ :=
            fun heq ↦ hjk1 (congrArg Fin.val heq)
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, listSwapAdj_getElem_of_ne hj_η₁ hjk hjk1]
          simp [hact₁]
  obtain ⟨d, ε, _, hswap⟩ := adjacentSwap_isDiamondSwap τ η₁ k hk₁ hcomp
  rw [← hη₂_eq] at hswap
  exact ⟨d, ε, hswap⟩

private lemma exists_diamondSwapSeq_of_isChain {S : Type*} [PartialOrder S] [Fintype S]
    (τ : LinearExt S) {I J : LowerSet S} (hIJ : I ≤ J) :
    ∀ (es : List {e : Fin (Nat.card {x : S // x ∈ J ∧ x ∉ I}) ≃ {x : S // x ∈ J ∧ x ∉ I} //
        Equiv.IsLinearExtension e})
      {e₁ e₂} {n : ℕ},
      es.head? = some e₁ → es.getLast? = some e₂ →
      es.IsChain IsLinearExtAdjSwap → es.length = n + 1 →
      ∃ s : DiamondSwapSeq τ
          ((admissiblePathEquivLinearExt I J hIJ).symm e₁)
          ((admissiblePathEquivLinearExt I J hIJ).symm e₂),
        s.length = n
  | [], _, _, _, hhead, _, _, _ => by simp at hhead
  | [a], e₁, e₂, n, hhead, hlast, _, hlen => by
    have ha1 : a = e₁ := Option.some.inj hhead
    have ha2 : a = e₂ := Option.some.inj hlast
    subst ha1; subst ha2
    have hn : n = 0 := by simp at hlen; omega
    subst hn
    exact ⟨DiamondSwapSeq.nil _, DiamondSwapSeq.nil_length _⟩
  | a :: b :: rest, e₁, e₂, n, hhead, hlast, hchain, hlen => by
    have ha1 : a = e₁ := Option.some.inj hhead
    subst ha1
    cases n with
    | zero => simp at hlen
    | succ m =>
      rw [List.isChain_cons_cons] at hchain
      obtain ⟨d, ε, hswap⟩ := exists_isDiamondSwap_of_isLinearExtAdjSwap τ hIJ hchain.1
      have hlen' : (b :: rest).length = m + 1 := by simp at hlen ⊢; omega
      obtain ⟨s', hs'⟩ :=
        exists_diamondSwapSeq_of_isChain τ hIJ (b :: rest) rfl hlast hchain.2 hlen'
      exact ⟨DiamondSwapSeq.cons d ε hswap s', by rw [DiamondSwapSeq.cons_length, hs']⟩

private lemma exists_diamondSwapSeq_cast {S : Type*} [PartialOrder S] [Fintype S]
    {τ : LinearExt S} {I J : LowerSet S} {γ₁ γ₁' γ₂ γ₂' : AdmissiblePath I J}
    (h₁ : γ₁ = γ₁') (h₂ : γ₂ = γ₂') (s : DiamondSwapSeq τ γ₁ γ₂) :
    ∃ s' : DiamondSwapSeq τ γ₁' γ₂', s'.length = s.length := by
  subst h₁; subst h₂; exact ⟨s, rfl⟩

/-- The minimum number of diamond swaps between `γ` and `γ'` is bounded above by the relative
inversion count of their associated linear extensions of `J \ I`. -/
theorem minDiamondSwaps_le_relInversionCount {S : Type*} [PartialOrder S] [Fintype S]
    (τ : LinearExt S) {I J : LowerSet S} (γ γ' : AdmissiblePath I J) :
    minDiamondSwaps τ γ γ' ≤
      relInversionCount (admissiblePathEquivLinearExt I J γ.le γ).1
        (admissiblePathEquivLinearExt I J γ.le γ').1 := by
  let eqv := admissiblePathEquivLinearExt I J γ.le
  obtain ⟨es, hhead, hlast, hchain, hlen, _⟩ := inversion_bound_linearExt (eqv γ) (eqv γ')
  obtain ⟨s, hs⟩ := exists_diamondSwapSeq_of_isChain τ γ.le es hhead hlast hchain hlen
  obtain ⟨s₀, hs₀⟩ :=
    exists_diamondSwapSeq_cast (eqv.symm_apply_apply γ) (eqv.symm_apply_apply γ') s
  exact (minDiamondSwaps_le_length s₀).trans (hs₀.trans hs).le

/-- The minimum number of diamond swaps between same-endpoint paths `γ, γ'` is at most
`Nat.choose γ.length 2` (derived from `inversion_bound_linearExt` via
`minDiamondSwaps_le_relInversionCount`). -/
theorem minDiamondSwaps_le_choose {S : Type*} [PartialOrder S] [Fintype S] (τ : LinearExt S)
    {I J : LowerSet S} (γ γ' : AdmissiblePath I J) :
    minDiamondSwaps τ γ γ' ≤ Nat.choose γ.length 2 := by
  refine (minDiamondSwaps_le_relInversionCount τ γ γ').trans ?_
  rw [γ.length_eq_natCard]
  exact relInversionCount_le_choose _ _

end InversionsAndSwapDistance

/-! ### Reachability Along Bounded Swaps and the Order-Insensitivity Bound -/

section OrderInsensitivityBound

variable {S : Type*} [PartialOrder S] [Fintype S]

/-- Every diamond swapped in a single move on a path of length at most `H` is reachable from the
initial ideal `I` within depth `H`. -/
theorem IsDiamondSwap.isDiamondReachableWithin {τ : LinearExt S} {d : Diamond τ} {ε : ℤ}
    {I J : LowerSet S} {η₁ η₂ : AdmissiblePath I J} (h : IsDiamondSwap τ d ε η₁ η₂)
    {H : ℕ} (hH : η₁.length ≤ H) :
    IsDiamondReachableWithin I H d := by
  rcases (isDiamondSwap_iff τ d ε η₁ η₂).mp h with ⟨_, α, β, ⟨_, hη₁, _⟩ | ⟨_, hη₁, _⟩⟩
  · refine (isDiamondReachableWithin_iff I H d).mpr ⟨α, ?_⟩
    rw [hη₁, AdmissiblePath.append_length, AdmissiblePath.append_length,
      Diamond.lowerPath_length] at hH
    omega
  · refine (isDiamondReachableWithin_iff I H d).mpr ⟨α, ?_⟩
    rw [hη₁, AdmissiblePath.append_length, AdmissiblePath.append_length,
      Diamond.upperPath_length] at hH
    omega

/-- Along any diamond-swap sequence starting from a path `γ` of length at most `H`, every swapped
diamond is reachable from `I` within depth `H`. -/
theorem DiamondSwapSeq.forall_isDiamondReachableWithin {τ : LinearExt S} {I J : LowerSet S}
    {γ γ' : AdmissiblePath I J} (s : DiamondSwapSeq τ γ γ') {H : ℕ} (hH : γ.length ≤ H) :
    ∀ p ∈ s.swaps, IsDiamondReachableWithin I H p.1 := by
  induction s with
  | nil _ =>
    intro p hp
    rw [DiamondSwapSeq.nil_swaps] at hp
    cases hp
  | @cons γ₁ γ₂ _ d ε h rest ih =>
    intro p hp
    rw [DiamondSwapSeq.cons_swaps] at hp
    rcases List.mem_cons.mp hp with rfl | hp_rest
    · exact h.isDiamondReachableWithin hH
    · have hlen₂ : γ₂.length ≤ H := by
        rw [γ₂.length_eq_natCard, ← γ₁.length_eq_natCard]
        exact hH
      exact ih hlen₂ p hp_rest

private lemma abs_list_sum_le_length_mul :
    ∀ {l : List ℝ} {ε : ℝ}, (∀ x ∈ l, |x| ≤ ε) → |l.sum| ≤ (l.length : ℝ) * ε
  | [], _, _ => by simp
  | x :: xs, ε, h => by
    have hx : |x| ≤ ε := h x List.mem_cons_self
    have hxs : |xs.sum| ≤ (xs.length : ℝ) * ε :=
      abs_list_sum_le_length_mul fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    calc |(x :: xs).sum|
        = |x + xs.sum| := by simp
      _ ≤ |x| + |xs.sum| := abs_add_le x xs.sum
      _ ≤ ε + (xs.length : ℝ) * ε := add_le_add hx hxs
      _ = ((x :: xs).length : ℝ) * ε := by simp [ Nat.cast_add]; ring

/-- Pure edge-field order-insensitivity bound: if `|diamondCurvature g d| ≤ ε` (`0 ≤ ε`) for every
diamond reachable from `I` within depth `H`, then for any `L ≤ H` and `γ, γ' ∈ Γ_L(I, J)`,
`|V_g(γ) - V_g(γ')| ≤ N_swap(γ, γ') * ε ≤ (L.choose 2) * ε ≤ (H.choose 2) * ε`. -/
theorem order_insensitivity_bound_edgeField (g : EdgeField S) (τ : LinearExt S)
    (I : LowerSet S) (H : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hbound : ∀ d : Diamond τ, IsDiamondReachableWithin I H d → |diamondCurvature g d| ≤ ε)
    {J : LowerSet S} {L : ℕ} (hLH : L ≤ H) (γ γ' : AdmissiblePath.Bounded L I J) :
    |pathValuation g γ.1 - pathValuation g γ'.1| ≤ (minDiamondSwaps τ γ.1 γ'.1 : ℝ) * ε ∧
    (minDiamondSwaps τ γ.1 γ'.1 : ℝ) * ε ≤ (Nat.choose L 2 : ℝ) * ε ∧
    (Nat.choose L 2 : ℝ) * ε ≤ (Nat.choose H 2 : ℝ) * ε := by
  obtain ⟨s, hs_len⟩ := exists_diamondSwapSeq_minDiamondSwaps τ γ.1 γ'.1
  have hreach := s.forall_isDiamondReachableWithin (γ.2.trans hLH)
  have h1 : |pathValuation g γ.1 - pathValuation g γ'.1| ≤
      (minDiamondSwaps τ γ.1 γ'.1 : ℝ) * ε := by
    rw [abs_sub_comm, swap_sum_identity g s]
    calc |(s.swaps.map fun p ↦ (p.2 : ℝ) * diamondCurvature g p.1).sum|
        ≤ ((s.swaps.map fun p ↦ (p.2 : ℝ) * diamondCurvature g p.1).length : ℝ) * ε := by
          refine abs_list_sum_le_length_mul fun x hx ↦ ?_
          rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
          rw [abs_mul]
          have hsign : |(p.2 : ℝ)| = 1 := by
            rcases s.swaps_mem_sign p hp with hp2 | hp2 <;> simp [hp2]
          rw [hsign, one_mul]
          exact hbound p.1 (hreach p hp)
      _ = (minDiamondSwaps τ γ.1 γ'.1 : ℝ) * ε := by
          rw [List.length_map, ← s.length_def, hs_len]
  have h2 : (minDiamondSwaps τ γ.1 γ'.1 : ℝ) * ε ≤ (Nat.choose L 2 : ℝ) * ε := by
    have hsw : minDiamondSwaps τ γ.1 γ'.1 ≤ Nat.choose L 2 :=
      (minDiamondSwaps_le_choose τ γ.1 γ'.1).trans (Nat.choose_mono 2 γ.2)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsw) hε
  have h3 : (Nat.choose L 2 : ℝ) * ε ≤ (Nat.choose H 2 : ℝ) * ε :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_mono 2 hLH)) hε
  exact ⟨h1, h2, h3⟩

section CausalOrderBound

variable {𝒳 : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace 𝒳]

/-- Order-insensitivity bound under statewise additive structural mean (**C4**): if every diamond
reachable from `z.1` within depth `H` satisfies `|reachableOrderEffect M τ z d hd.base_le| ≤ ε`
with `0 ≤ ε`, then for any `J` (`z.1 ≤ J`), any `L ≤ H`, and all `γ, γ' ∈ Γ_L(z.1, J)`,
`|Q_z(γ) - Q_z(γ')| ≤ N_swap(γ, γ') * ε ≤ (L.choose 2) * ε ≤ (H.choose 2) * ε`. -/
theorem order_insensitivity_bound (M : LongitudinalCausalModel S 𝒳)
    (hC4 : HasAdditiveStructuralMean M) (τ : LinearExt S) (z : LowerSet S × 𝒳) (H : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hbound : ∀ (d : Diamond τ) (hd : IsDiamondReachableWithin z.1 H d),
      |reachableOrderEffect M τ z d hd.base_le| ≤ ε)
    {J : LowerSet S} {L : ℕ} (hLH : L ≤ H) (γ γ' : AdmissiblePath.Bounded L z.1 J) :
    |M.QValue γ.1 z - M.QValue γ'.1 z| ≤ (minDiamondSwaps τ γ.1 γ'.1 : ℝ) * ε ∧
    (minDiamondSwaps τ γ.1 γ'.1 : ℝ) * ε ≤ (Nat.choose L 2 : ℝ) * ε ∧
    (Nat.choose L 2 : ℝ) * ε ≤ (Nat.choose H 2 : ℝ) * ε := by
  rw [structuralEdgeField_spec M hC4 z γ.1, structuralEdgeField_spec M hC4 z γ'.1]
  refine order_insensitivity_bound_edgeField (structuralEdgeField M hC4 z) τ z.1 H hε
    (fun d hd ↦ ?_) hLH γ γ'
  rw [← hC4.reachableOrderEffect_eq_diamondCurvature τ z d hd.base_le]
  exact hbound d hd

/-- Corollary of `order_insensitivity_bound` deriving `0 ≤ ε` automatically whenever at least one
diamond is reachable from `z.1` within depth `H`. -/
theorem order_insensitivity_bound_of_reachableDiamond (M : LongitudinalCausalModel S 𝒳)
    (hC4 : HasAdditiveStructuralMean M) (τ : LinearExt S) (z : LowerSet S × 𝒳) (H : ℕ)
    {ε : ℝ} (hne : ∃ d : Diamond τ, IsDiamondReachableWithin z.1 H d)
    (hbound : ∀ (d : Diamond τ) (hd : IsDiamondReachableWithin z.1 H d),
      |reachableOrderEffect M τ z d hd.base_le| ≤ ε)
    {J : LowerSet S} {L : ℕ} (hLH : L ≤ H) (γ γ' : AdmissiblePath.Bounded L z.1 J) :
    |M.QValue γ.1 z - M.QValue γ'.1 z| ≤ (minDiamondSwaps τ γ.1 γ'.1 : ℝ) * ε ∧
    (minDiamondSwaps τ γ.1 γ'.1 : ℝ) * ε ≤ (Nat.choose L 2 : ℝ) * ε ∧
    (Nat.choose L 2 : ℝ) * ε ≤ (Nat.choose H 2 : ℝ) * ε := by
  obtain ⟨d₀, hd₀⟩ := hne
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hbound d₀ hd₀)
  exact order_insensitivity_bound M hC4 τ z H hε hbound hLH γ γ'

end CausalOrderBound

end OrderInsensitivityBound

/-! ### Dynamic Programming on the Truncated Ideal Lattice -/

section DynamicProgramming

section TruncatedDAG

/-- Depth-`H` truncation of the upward-oriented Hasse digraph of `LowerSet S`, induced on the set
of ideals reachable from `I` within at most `H` admissible additions. -/
def truncatedHasseDigraph {S : Type*} [PartialOrder S] (I : LowerSet S) (H : ℕ) :
    Digraph {K : LowerSet S // ∃ γ : AdmissiblePath I K, γ.length ≤ H} where
  Adj K₁ K₂ := K₁.1 ⋖ K₂.1

lemma truncatedHasseDigraph_def {S : Type*} [PartialOrder S] (I : LowerSet S) (H : ℕ) :
    truncatedHasseDigraph I H = ⟨fun K₁ K₂ ↦ K₁.1 ⋖ K₂.1⟩ := by
  rfl

@[simp, grind =]
lemma truncatedHasseDigraph_adj {S : Type*} [PartialOrder S] (I : LowerSet S) (H : ℕ)
    (K₁ K₂ : {K : LowerSet S // ∃ γ : AdmissiblePath I K, γ.length ≤ H}) :
    (truncatedHasseDigraph I H).Adj K₁ K₂ ↔ K₁.1 ⋖ K₂.1 := by
  rfl

/-- Characterization of `truncatedHasseDigraph I H` as the subdigraph of `hasseDigraph S` induced
on ideals reachable from `I` within depth `H`. -/
lemma truncatedHasseDigraph_eq_induce {S : Type*} [PartialOrder S] (I : LowerSet S) (H : ℕ) :
    truncatedHasseDigraph I H =
      (hasseDigraph S).induce {K : LowerSet S | ∃ γ : AdmissiblePath I K, γ.length ≤ H} := by
  ext K₁ K₂
  rw [truncatedHasseDigraph_adj, Digraph.induce_adj, hasseDigraph_adj]

/-- Every covering step `K₁ ⋖ K₂` in `LowerSet S` strictly increases ideal cardinality
`(sdiffFinset ⊥ K₁).card < (sdiffFinset ⊥ K₂).card`. -/
lemma sdiffFinset_bot_card_lt_of_covBy {S : Type*} [PartialOrder S] [Fintype S]
    {K₁ K₂ : LowerSet S} (hcov : K₁ ⋖ K₂) :
    (sdiffFinset ⊥ K₁).card < (sdiffFinset ⊥ K₂).card := by
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · rw [mem_sdiffFinset_iff] at hx ⊢
    exact ⟨hcov.lt.le hx.1, hx.2⟩
  · refine hcov.lt.not_ge fun x hx₂ ↦ ?_
    have hx₁ := hsub ((mem_sdiffFinset_iff ⊥ K₂ x).mpr ⟨hx₂, LowerSet.notMem_bot⟩)
    exact ((mem_sdiffFinset_iff ⊥ K₁ x).mp hx₁).1

/-- The upward-oriented Hasse digraph `hasseDigraph S` of `LowerSet S` is directed-acyclic. -/
theorem hasseDigraph_isAcyclic (S : Type*) [PartialOrder S] :
    (hasseDigraph S).IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  have hlt : ∀ {K₁ K₂ : LowerSet S}, Relation.TransGen (hasseDigraph S).Adj K₁ K₂ → K₁ < K₂ := by
    intro K₁ K₂ h
    induction h with
    | single hadj => exact (hasseDigraph_adj S _ _).mp hadj |>.lt
    | tail _ hadj ih => exact ih.trans ((hasseDigraph_adj S _ _).mp hadj |>.lt)
  exact fun K hKK ↦ lt_irrefl K (hlt hKK)

/-- The depth-`H` truncated reachable Hasse digraph `truncatedHasseDigraph I H` is
directed-acyclic. -/
theorem truncatedHasseDigraph_isAcyclic {S : Type*} [PartialOrder S] (I : LowerSet S) (H : ℕ) :
    (truncatedHasseDigraph I H).IsAcyclic := by
  rw [truncatedHasseDigraph_eq_induce]
  exact (hasseDigraph_isAcyclic S).induce _

/-- For a finite poset `S`, the vertex set of `truncatedHasseDigraph I H` is finite and nonempty,
and `truncatedHasseDigraph I H` is directed-acyclic. -/
theorem truncatedHasseDigraph_finite_and_acyclic {S : Type*} [PartialOrder S] [Finite S]
    (I : LowerSet S) (H : ℕ) :
    Finite {K : LowerSet S // ∃ γ : AdmissiblePath I K, γ.length ≤ H} ∧
    Nonempty {K : LowerSet S // ∃ γ : AdmissiblePath I K, γ.length ≤ H} ∧
    (truncatedHasseDigraph I H).IsAcyclic :=
  ⟨Subtype.finite,
   ⟨⟨I, AdmissiblePath.nil I, (AdmissiblePath.nil_length I).trans_le (Nat.zero_le H)⟩⟩,
   truncatedHasseDigraph_isAcyclic I H⟩

/-- Out-neighbor closure of `truncatedHasseDigraph I H`: if `K` is reachable from `I` in `≤ h`
steps with `h < H`, then every admissible addition `a ∈ admissibleAdditions K` leads to a vertex in
`truncatedHasseDigraph I H` connected by a directed covering arc. -/
theorem truncatedHasseDigraph_step {S : Type*} [PartialOrder S] {I K : LowerSet S}
    {H h : ℕ} (hh : h < H) {γ : AdmissiblePath I K} (hγ : γ.length ≤ h)
    {a : S} (ha : a ∈ admissibleAdditions K) :
    ∃ (hK : ∃ η : AdmissiblePath I K, η.length ≤ H)
      (hKa : ∃ η : AdmissiblePath I (insertAdmissible K a ha), η.length ≤ H),
      (truncatedHasseDigraph I H).Adj ⟨K, hK⟩ ⟨insertAdmissible K a ha, hKa⟩ := by
  have hK : ∃ η : AdmissiblePath I K, η.length ≤ H := ⟨γ, hγ.trans hh.le⟩
  have hKa : ∃ η : AdmissiblePath I (insertAdmissible K a ha), η.length ≤ H := by
    refine ⟨γ.append (AdmissiblePath.cons a ha (AdmissiblePath.nil (insertAdmissible K a ha))), ?_⟩
    rw [AdmissiblePath.append_length, AdmissiblePath.cons_length, AdmissiblePath.nil_length]
    omega
  exact ⟨hK, hKa, (truncatedHasseDigraph_adj I H _ _).mpr (insertAdmissible_covBy K a ha)⟩

end TruncatedDAG

section BellmanRecursion

variable {S : Type*} [PartialOrder S] [Fintype S]

/-- Remaining-horizon Bellman value function $V^{\mathrm{DP}}_r(K)$ giving the maximum valuation of
an admissible path of length at most `r` starting at ideal `K`, defined by finite `Finset`
recursion over `admissibleAdditionsFinset K` along covering arcs of `truncatedHasseDigraph`. -/
noncomputable def dpValueRem (g : EdgeField S) : ℕ → LowerSet S → ℝ
  | 0, _ => 0
  | r + 1, K =>
    let _ : DecidableEq ℝ := Classical.decEq ℝ
    (insert (0 : ℝ)
      ((admissibleAdditionsFinset K).attach.image fun a ↦
        g ⟨K, a.1, (mem_admissibleAdditionsFinset_iff K a.1).mp a.2⟩ +
          dpValueRem g r
            (insertAdmissible K a.1 ((mem_admissibleAdditionsFinset_iff K a.1).mp a.2)))).max'
      (Finset.insert_nonempty _ _)

@[simp]
lemma dpValueRem_zero (g : EdgeField S) (K : LowerSet S) :
    dpValueRem g 0 K = 0 := by
  rfl

lemma dpValueRem_succ (g : EdgeField S) (r : ℕ) (K : LowerSet S) :
    dpValueRem g (r + 1) K =
      let _ : DecidableEq ℝ := Classical.decEq ℝ
      (insert (0 : ℝ)
        ((admissibleAdditionsFinset K).attach.image fun a ↦
          g ⟨K, a.1, (mem_admissibleAdditionsFinset_iff K a.1).mp a.2⟩ +
            dpValueRem g r
              (insertAdmissible K a.1 ((mem_admissibleAdditionsFinset_iff K a.1).mp a.2)))).max'
        (Finset.insert_nonempty _ _) := by
  rfl

/-- Nonnegativity `0 ≤ dpValueRem g r K` (attained by stopping immediately with the empty path). -/
lemma dpValueRem_nonneg (g : EdgeField S) (r : ℕ) (K : LowerSet S) :
    0 ≤ dpValueRem g r K := by
  cases r with
  | zero => rw [dpValueRem_zero]
  | succ r =>
    let _ : DecidableEq ℝ := Classical.decEq ℝ
    rw [dpValueRem_succ]
    exact Finset.le_max' _ 0 (Finset.mem_insert_self 0 _)

/-- Bellman inequality: each admissible step `a ∈ admissibleAdditions K` followed by optimal
continuation of length `≤ r` is bounded above by `dpValueRem g (r + 1) K`. -/
lemma add_dpValueRem_le_succ (g : EdgeField S) (r : ℕ) (K : LowerSet S)
    {a : S} (ha : a ∈ admissibleAdditions K) :
    g ⟨K, a, ha⟩ + dpValueRem g r (insertAdmissible K a ha) ≤ dpValueRem g (r + 1) K := by
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  rw [dpValueRem_succ]
  have ha' : a ∈ admissibleAdditionsFinset K := (mem_admissibleAdditionsFinset_iff K a).mpr ha
  refine Finset.le_max' _ _ (Finset.mem_insert_of_mem ?_)
  exact Finset.mem_image.mpr ⟨⟨a, ha'⟩, Finset.mem_attach _ _, rfl⟩

/-- Attainment of the Bellman maximum at remaining horizon `r + 1`: either stopping yields `0`, or
some admissible addition `a ∈ admissibleAdditions K` achieves `dpValueRem g (r + 1) K`. -/
lemma dpValueRem_succ_eq_zero_or_exists (g : EdgeField S) (r : ℕ) (K : LowerSet S) :
    dpValueRem g (r + 1) K = 0 ∨
      ∃ (a : S) (ha : a ∈ admissibleAdditions K),
        dpValueRem g (r + 1) K = g ⟨K, a, ha⟩ + dpValueRem g r (insertAdmissible K a ha) := by
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  have hmem :
      dpValueRem g (r + 1) K ∈
        insert (0 : ℝ)
          ((admissibleAdditionsFinset K).attach.image fun a ↦
            g ⟨K, a.1, (mem_admissibleAdditionsFinset_iff K a.1).mp a.2⟩ +
              dpValueRem g r
                (insertAdmissible K a.1 ((mem_admissibleAdditionsFinset_iff K a.1).mp a.2))) := by
    rw [dpValueRem_succ]
    exact Finset.max'_mem _ _
  rcases Finset.mem_insert.mp hmem with h0 | himg
  · exact Or.inl h0
  · obtain ⟨⟨a, ha'⟩, _, heq⟩ := Finset.mem_image.mp himg
    exact Or.inr ⟨a, (mem_admissibleAdditionsFinset_iff K a).mp ha', heq.symm⟩

/-- Least-upper-bound characterization of `dpValueRem g (r + 1) K`. -/
lemma dpValueRem_succ_le_iff (g : EdgeField S) (r : ℕ) (K : LowerSet S) (c : ℝ) :
    dpValueRem g (r + 1) K ≤ c ↔
      0 ≤ c ∧ ∀ (a : S) (ha : a ∈ admissibleAdditions K),
        g ⟨K, a, ha⟩ + dpValueRem g r (insertAdmissible K a ha) ≤ c := by
  refine ⟨fun h ↦ ⟨(dpValueRem_nonneg g (r + 1) K).trans h,
    fun a ha ↦ (add_dpValueRem_le_succ g r K ha).trans h⟩, fun ⟨h0, hall⟩ ↦ ?_⟩
  rcases dpValueRem_succ_eq_zero_or_exists g r K with heq0 | ⟨a, ha, heqa⟩
  · exact heq0 ▸ h0
  · exact heqa ▸ hall a ha

/-- Stage-indexed Bellman value $U_h(K) := V^{\mathrm{DP}}_{H - h}(K)$ at stage `h ≤ H` under
horizon `H`. -/
noncomputable def dpStageValue (g : EdgeField S) (H h : ℕ) (K : LowerSet S) : ℝ :=
  dpValueRem g (H - h) K

lemma dpStageValue_def (g : EdgeField S) (H h : ℕ) (K : LowerSet S) :
    dpStageValue g H h K = dpValueRem g (H - h) K := by
  rfl

/-- Terminal boundary condition $U_H(K) = 0$. -/
@[simp]
theorem dpStageValue_terminal (g : EdgeField S) (H : ℕ) (K : LowerSet S) :
    dpStageValue g H H K = 0 := by
  simp [dpStageValue_def]

/-- Backward Bellman step equation for `h < H`: $U_h(K) = \max\{0, \max_{a \in \mathcal{A}(K)}
[g(K, a) + U_{h+1}(K \cup \{a\})]\}$, stated via nonnegativity, upper-bound dominance over all
admissible additions, and attainment. -/
theorem dpStageValue_step (g : EdgeField S) {H h : ℕ} (hh : h < H) (K : LowerSet S) :
    0 ≤ dpStageValue g H h K ∧
    (∀ (a : S) (ha : a ∈ admissibleAdditions K),
      g ⟨K, a, ha⟩ + dpStageValue g H (h + 1) (insertAdmissible K a ha) ≤ dpStageValue g H h K) ∧
    (dpStageValue g H h K = 0 ∨
      ∃ (a : S) (ha : a ∈ admissibleAdditions K),
        dpStageValue g H h K =
          g ⟨K, a, ha⟩ + dpStageValue g H (h + 1) (insertAdmissible K a ha)) := by
  have hsub : H - h = (H - (h + 1)) + 1 := by omega
  simp only [dpStageValue_def, hsub]
  exact ⟨dpValueRem_nonneg g _ K,
    fun a ha ↦ add_dpValueRem_le_succ g _ K ha,
    dpValueRem_succ_eq_zero_or_exists g _ K⟩

omit [Fintype S] in
private def mkBoundedFrom {r : ℕ} {K J : LowerSet S} (γ : AdmissiblePath K J) (h : γ.length ≤ r) :
    AdmissiblePath.BoundedFrom r K :=
  ⟨J, ⟨γ, h⟩⟩

/-- Recursive extraction of a maximizing horizon-bounded admissible path in $\Gamma_r(K)$ from the
finite `Finset` Bellman recursion `dpValueRem`. -/
noncomputable def dpOptimalPath (g : EdgeField S) :
    ∀ (r : ℕ) (K : LowerSet S), AdmissiblePath.BoundedFrom r K
  | 0, K => mkBoundedFrom (AdmissiblePath.nil K) (by rw [AdmissiblePath.nil_length])
  | r + 1, K =>
    if h0 : dpValueRem g (r + 1) K = 0 then
      mkBoundedFrom (AdmissiblePath.nil K) (by
        rw [AdmissiblePath.nil_length]
        exact Nat.zero_le (r + 1))
    else
      let hex := (dpValueRem_succ_eq_zero_or_exists g r K).resolve_left h0
      let a : S := Classical.choose hex
      let ha : a ∈ admissibleAdditions K := Classical.choose (Classical.choose_spec hex)
      let sub := dpOptimalPath g r (insertAdmissible K a ha)
      mkBoundedFrom (AdmissiblePath.cons a ha sub.2.1) (by
        rw [AdmissiblePath.cons_length]
        exact Nat.succ_le_succ sub.2.2)

/-- Every admissible path starting at `K` of length at most `r` has valuation bounded above by
`dpValueRem g r K`. -/
theorem pathValuation_le_dpValueRem (g : EdgeField S) :
    ∀ (r : ℕ) (K : LowerSet S) (p : AdmissiblePath.BoundedFrom r K),
      pathValuation g p.2.1 ≤ dpValueRem g r K
  | 0, K, ⟨J, ⟨γ, hlen⟩⟩ => by
    change pathValuation g γ ≤ dpValueRem g 0 K
    have hact : γ.actions = [] :=
      List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (γ.length_def ▸ hlen))
    have hKJ : K = J := by
      have hend := γ.end_eq
      rw [hact, walkIdeal_nil] at hend
      exact hend
    subst hKJ
    have hγ : γ = AdmissiblePath.nil K := by
      ext1; simpa [AdmissiblePath.nil_actions] using hact
    rw [hγ, pathValuation_nil, dpValueRem_zero]
  | r + 1, K, ⟨J, ⟨γ, hlen⟩⟩ => by
    change pathValuation g γ ≤ dpValueRem g (r + 1) K
    cases hact : γ.actions with
    | nil =>
      have hKJ : K = J := by
        have hend := γ.end_eq
        rw [hact, walkIdeal_nil] at hend
        exact hend
      subst hKJ
      have hγ : γ = AdmissiblePath.nil K := by
        ext1; simpa [AdmissiblePath.nil_actions] using hact
      rw [hγ, pathValuation_nil]
      exact dpValueRem_nonneg g (r + 1) K
    | cons a as =>
      have hadm := γ.admissible
      rw [hact, isAdmissibleFrom_cons] at hadm
      rcases hadm with ⟨ha, has⟩
      rw [stepIdeal_eq_insertAdmissible K a ha] at has
      have hend := γ.end_eq
      rw [hact, walkIdeal_cons, stepIdeal_eq_insertAdmissible K a ha] at hend
      let γ' : AdmissiblePath (insertAdmissible K a ha) J := ⟨as, has, hend⟩
      have hγ : γ = AdmissiblePath.cons a ha γ' := by
        ext1; simpa [AdmissiblePath.cons_actions, γ'] using hact
      have hγ'_len : γ'.length ≤ r := by
        rw [hγ, AdmissiblePath.cons_length] at hlen
        exact Nat.le_of_succ_le_succ hlen
      have ih : pathValuation g γ' ≤ dpValueRem g r (insertAdmissible K a ha) :=
        pathValuation_le_dpValueRem g r (insertAdmissible K a ha) ⟨J, ⟨γ', hγ'_len⟩⟩
      rw [hγ, pathValuation_cons]
      exact (add_le_add_right ih _).trans (add_dpValueRem_le_succ g r K ha)

/-- The path `dpOptimalPath g r K` achieves valuation equal to `dpValueRem g r K`. -/
theorem pathValuation_dpOptimalPath (g : EdgeField S) :
    ∀ (r : ℕ) (K : LowerSet S),
      pathValuation g (dpOptimalPath g r K).2.1 = dpValueRem g r K
  | 0, K => by
    have hopt : dpOptimalPath g 0 K =
        mkBoundedFrom (AdmissiblePath.nil K) (by rw [AdmissiblePath.nil_length]) := rfl
    have hval := congrArg (fun p : AdmissiblePath.BoundedFrom 0 K ↦ pathValuation g p.2.1) hopt
    dsimp only [mkBoundedFrom] at hval
    rw [hval, pathValuation_nil, dpValueRem_zero]
  | r + 1, K => by
    by_cases h0 : dpValueRem g (r + 1) K = 0
    · have hopt : dpOptimalPath g (r + 1) K =
          mkBoundedFrom (AdmissiblePath.nil K)
            (by rw [AdmissiblePath.nil_length]; exact Nat.zero_le (r + 1)) := by
        unfold dpOptimalPath
        exact dite_eq_left h0
      have hval :=
        congrArg (fun p : AdmissiblePath.BoundedFrom (r + 1) K ↦ pathValuation g p.2.1) hopt
      dsimp only [mkBoundedFrom] at hval
      rw [hval, pathValuation_nil, h0]
    · let hex := (dpValueRem_succ_eq_zero_or_exists g r K).resolve_left h0
      let a : S := Classical.choose hex
      let ha : a ∈ admissibleAdditions K := Classical.choose (Classical.choose_spec hex)
      let sub := dpOptimalPath g r (insertAdmissible K a ha)
      have hopt : dpOptimalPath g (r + 1) K =
          mkBoundedFrom (AdmissiblePath.cons a ha sub.2.1)
            (by rw [AdmissiblePath.cons_length]; exact Nat.succ_le_succ sub.2.2) := by
        unfold dpOptimalPath
        exact dite_eq_right h0
      have ha_eq : dpValueRem g (r + 1) K =
          g ⟨K, a, ha⟩ + dpValueRem g r (insertAdmissible K a ha) :=
        Classical.choose_spec (Classical.choose_spec hex)
      have hval :=
        congrArg (fun p : AdmissiblePath.BoundedFrom (r + 1) K ↦ pathValuation g p.2.1) hopt
      dsimp only [mkBoundedFrom] at hval
      rw [hval, pathValuation_cons, pathValuation_dpOptimalPath g r (insertAdmissible K a ha),
        ← ha_eq]

end BellmanRecursion

section CausalDP

variable {S 𝒳 : Type*} [PartialOrder S] [Fintype S]
  [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace 𝒳]

/-- Dynamic programming on the truncated ideal lattice under **C4**: for every initial state `z`
and finite horizon `H`, the optimal path set `optimalBoundedPaths M z H` is nonempty, contains the
Bellman policy path `dpOptimalPath (structuralEdgeField M hC4 z) H z.1` obtained by finite
dynamic-programming recursion on `truncatedHasseDigraph z.1 H`, and has optimal value
`dpStageValue (structuralEdgeField M hC4 z) H 0 z.1`. -/
theorem dp_main (M : LongitudinalCausalModel S 𝒳) (hC4 : HasAdditiveStructuralMean M)
    (z : LowerSet S × 𝒳) (H : ℕ) :
    (optimalBoundedPaths M z H).Nonempty ∧
    dpOptimalPath (structuralEdgeField M hC4 z) H z.1 ∈ optimalBoundedPaths M z H ∧
    M.QValue (dpOptimalPath (structuralEdgeField M hC4 z) H z.1).2.1 z =
      dpStageValue (structuralEdgeField M hC4 z) H 0 z.1 := by
  let g := structuralEdgeField M hC4 z
  have hval : M.QValue (dpOptimalPath g H z.1).2.1 z = dpStageValue g H 0 z.1 := by
    rw [structuralEdgeField_spec M hC4 z (dpOptimalPath g H z.1).2.1,
      pathValuation_dpOptimalPath g H z.1, dpStageValue_def, Nat.sub_zero]
  have hmem : dpOptimalPath g H z.1 ∈ optimalBoundedPaths M z H := by
    rw [mem_optimalBoundedPaths_iff]
    intro q
    rw [hval, dpStageValue_def, Nat.sub_zero, structuralEdgeField_spec M hC4 z q.2.1]
    exact pathValuation_le_dpValueRem g H z.1 q
  exact ⟨⟨dpOptimalPath g H z.1, hmem⟩, hmem, hval⟩

/-- Exact characterization of all horizon-`H` optimal paths under **C4** via `dpStageValue`. -/
theorem mem_optimalBoundedPaths_iff_QValue_eq_dpStageValue (M : LongitudinalCausalModel S 𝒳)
    (hC4 : HasAdditiveStructuralMean M) (z : LowerSet S × 𝒳) (H : ℕ)
    (p : AdmissiblePath.BoundedFrom H z.1) :
    p ∈ optimalBoundedPaths M z H ↔
      M.QValue p.2.1 z = dpStageValue (structuralEdgeField M hC4 z) H 0 z.1 := by
  obtain ⟨_, hopt_mem, hopt_val⟩ := dp_main M hC4 z H
  refine ⟨fun hp ↦ le_antisymm ?_ ?_, fun hp ↦ ?_⟩
  · rw [← hopt_val]
    exact (mem_optimalBoundedPaths_iff M z H _).mp hopt_mem p
  · rw [← hopt_val]
    exact (mem_optimalBoundedPaths_iff M z H p).mp hp _
  · rw [mem_optimalBoundedPaths_iff]
    intro q
    rw [hp, ← hopt_val]
    exact (mem_optimalBoundedPaths_iff M z H _).mp hopt_mem q

end CausalDP

end DynamicProgramming

/-! ### Non-Degenerate Planning Witnesses on `Bool × Bool` -/

section Witnesses

private lemma boolProdCurvatureField_apply_eq (e : AdmissibleEdge (Bool × Bool)) :
    boolProdCurvatureField e =
      if e.act = (false, true) ∧ (true, false) ∉ e.base then 1 else 0 :=
  rfl

private lemma boolProd_eq_boolProdDiamond (d : Diamond boolProdLinearExt) :
    d = boolProdDiamond := by
  have hinc := d.incomp
  have hfst_cases : d.fst = (true, false) ∨ d.fst = (false, true) := by
    rcases hf : d.fst with ⟨_ | _, _ | _⟩
    · exfalso; apply hinc.1; rw [hf]
      rcases d.snd with ⟨_ | _, _ | _⟩ <;> decide
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exfalso; apply hinc.2; rw [hf]
      rcases d.snd with ⟨_ | _, _ | _⟩ <;> decide
  have hsnd_cases : d.snd = (true, false) ∨ d.snd = (false, true) := by
    rcases hs : d.snd with ⟨_ | _, _ | _⟩
    · exfalso; apply hinc.2; rw [hs]
      rcases d.fst with ⟨_ | _, _ | _⟩ <;> decide
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exfalso; apply hinc.1; rw [hs]
      rcases d.fst with ⟨_ | _, _ | _⟩ <;> decide
  have hlt := d.lt_tau
  have hfst : d.fst = (true, false) := by
    rcases hfst_cases with h1 | h1 <;> rcases hsnd_cases with h2 | h2
    · exact (d.ne (h1.trans h2.symm)).elim
    · exact h1
    · rw [h1, h2] at hlt
      exact absurd hlt (by decide)
    · exact (d.ne (h1.trans h2.symm)).elim
  have hsnd : d.snd = (false, true) := by
    rcases hsnd_cases with h2 | h2
    · exact (d.ne (hfst.trans h2.symm)).elim
    · exact h2
  have hbase : d.base = boolProdDiamond.base := by
    rw [boolProdDiamond_base_eq]
    ext x
    change x ∈ d.base ↔ x ≤ (false, false)
    have hff_mem : ((false, false) : Bool × Bool) ∈ d.base := by
      have hlt_ff : ((false, false) : Bool × Bool) < d.fst := by
        rw [hfst]; exact lt_of_le_of_ne (by decide) (by decide)
      exact (mem_admissibleAdditions_iff d.base d.fst).mp d.fst_mem |>.2 _ hlt_ff
    have htf_nmem : ((true, false) : Bool × Bool) ∉ d.base := by
      rw [← hfst]; exact d.fst_mem.1
    have hft_nmem : ((false, true) : Bool × Bool) ∉ d.base := by
      rw [← hsnd]; exact d.snd_mem.1
    rcases x with ⟨_ | _, _ | _⟩
    · exact ⟨fun _ ↦ le_rfl, fun _ ↦ hff_mem⟩
    · exact ⟨fun hx ↦ (hft_nmem hx).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun hx ↦ (htf_nmem hx).elim, fun h ↦ absurd h (by decide)⟩
    · refine ⟨fun hx ↦ ?_, fun h ↦ absurd h (by decide)⟩
      exact (htf_nmem (d.base.lower (by decide : ((true, false) : Bool × Bool) ≤ (true, true))
        hx)).elim
  exact Diamond.ext hbase hfst hsnd

private lemma boolProdCurvatureField_sum_le_one :
    ∀ {es : List (AdmissibleEdge (Bool × Bool))},
      (es.map AdmissibleEdge.act).Nodup →
      (es.map boolProdCurvatureField).sum ≤ 1
  | [], _ => by simp
  | e :: tl, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hnotmem, hnd_tl⟩
    simp only [List.map_cons, List.sum_cons]
    by_cases hact : e.act = (false, true)
    · have htl_zero : (tl.map boolProdCurvatureField).sum = 0 := by
        refine List.sum_eq_zero fun v hv ↦ ?_
        rcases List.mem_map.mp hv with ⟨e', he', rfl⟩
        have he'_ne : e'.act ≠ (false, true) := fun h ↦
          hnotmem (hact.symm ▸ h ▸ List.mem_map_of_mem he')
        rw [boolProdCurvatureField_apply_eq]
        simp [he'_ne]
      have he_le : boolProdCurvatureField e ≤ 1 := by
        rw [boolProdCurvatureField_apply_eq]
        split_ifs <;> norm_num
      linarith
    · have he_zero : boolProdCurvatureField e = 0 := by
        rw [boolProdCurvatureField_apply_eq]
        simp [hact]
      have htl_le := boolProdCurvatureField_sum_le_one hnd_tl
      linarith

/-- Concrete non-degenerate planning witness on `Bool × Bool`:
1. `minDiamondSwaps boolProdLinearExt boolProdPath₁ boolProdPath₂ = 1`;
2. the first inequality of `order_insensitivity_bound_edgeField` holds with equality (`1 = 1 * 1`)
   for `boolProdCurvatureField` at horizon `H = 4` with `ε = 1`;
3. `dpValueRem boolProdCurvatureField 4 ⊥ = 1`, and `dpOptimalPath` selects a path of strictly
   higher valuation (`1`) than the reference path `boolProdPath₁` (`0`). -/
theorem boolProd_planning_witness :
    minDiamondSwaps boolProdLinearExt boolProdPath₁ boolProdPath₂ = 1 ∧
    (∀ d : Diamond boolProdLinearExt,
      IsDiamondReachableWithin (⊥ : LowerSet (Bool × Bool)) 4 d →
      |diamondCurvature boolProdCurvatureField d| ≤ 1) ∧
    |pathValuation boolProdCurvatureField boolProdPath₁ -
        pathValuation boolProdCurvatureField boolProdPath₂| =
      (minDiamondSwaps boolProdLinearExt boolProdPath₁ boolProdPath₂ : ℝ) * 1 ∧
    dpValueRem boolProdCurvatureField 4 ⊥ = 1 ∧
    dpStageValue boolProdCurvatureField 4 0 ⊥ = 1 ∧
    pathValuation boolProdCurvatureField (dpOptimalPath boolProdCurvatureField 4 ⊥).2.1 = 1 ∧
    pathValuation boolProdCurvatureField boolProdPath₁ <
      pathValuation boolProdCurvatureField (dpOptimalPath boolProdCurvatureField 4 ⊥).2.1 := by
  obtain ⟨hκ, _, href, hscore, _, _, _, hval₂⟩ := boolProd_curvature_decomposition_witness
  have hval₁ : pathValuation boolProdCurvatureField boolProdPath₁ = 0 := by
    rw [referenceScore_def, href] at hscore
    exact hscore
  obtain ⟨hne, hswap, _, _⟩ := boolProd_isDiamondSwap
  have hmin_le : minDiamondSwaps boolProdLinearExt boolProdPath₁ boolProdPath₂ ≤ 1 :=
    minDiamondSwaps_le_length (DiamondSwapSeq.single boolProdDiamond 1 hswap)
  have hmin_ne : minDiamondSwaps boolProdLinearExt boolProdPath₁ boolProdPath₂ ≠ 0 :=
    fun h0 ↦ hne ((minDiamondSwaps_eq_zero_iff _ _ _).mp h0)
  have hmin : minDiamondSwaps boolProdLinearExt boolProdPath₁ boolProdPath₂ = 1 := by omega
  have hbound : ∀ d : Diamond boolProdLinearExt,
      IsDiamondReachableWithin (⊥ : LowerSet (Bool × Bool)) 4 d →
      |diamondCurvature boolProdCurvatureField d| ≤ 1 := by
    intro d _
    rw [boolProd_eq_boolProdDiamond d, hκ]
    norm_num
  have htight : |pathValuation boolProdCurvatureField boolProdPath₁ -
      pathValuation boolProdCurvatureField boolProdPath₂| =
      (minDiamondSwaps boolProdLinearExt boolProdPath₁ boolProdPath₂ : ℝ) * 1 := by
    rw [hval₁, hval₂, hmin]
    norm_num
  have hlen₂ : boolProdPath₂.length ≤ 4 := by
    rw [AdmissiblePath.length_def, boolProdPath₂_actions]
    decide
  have hdp_ge : 1 ≤ dpValueRem boolProdCurvatureField 4 ⊥ := by
    have hle := pathValuation_le_dpValueRem boolProdCurvatureField 4 ⊥ ⟨⊤, ⟨boolProdPath₂, hlen₂⟩⟩
    linarith
  have hdp_le : dpValueRem boolProdCurvatureField 4 ⊥ ≤ 1 := by
    rw [← pathValuation_dpOptimalPath boolProdCurvatureField 4 ⊥, pathValuation_def]
    let γ := (dpOptimalPath boolProdCurvatureField 4 ⊥).2.1
    have hnd : (γ.edges.map AdmissibleEdge.act).Nodup := by
      rw [γ.edges_map_act]
      exact γ.actions_nodup
    exact boolProdCurvatureField_sum_le_one hnd
  have hdp_eq : dpValueRem boolProdCurvatureField 4 ⊥ = 1 := le_antisymm hdp_le hdp_ge
  have hstage_eq : dpStageValue boolProdCurvatureField 4 0 ⊥ = 1 := by
    rw [dpStageValue_def, Nat.sub_zero, hdp_eq]
  have hopt_val :
      pathValuation boolProdCurvatureField (dpOptimalPath boolProdCurvatureField 4 ⊥).2.1 = 1 :=
    (pathValuation_dpOptimalPath boolProdCurvatureField 4 ⊥).trans hdp_eq
  refine ⟨hmin, hbound, htight, hdp_eq, hstage_eq, hopt_val, ?_⟩
  linarith

end Witnesses

end Papers.arxiv_2604_26472
