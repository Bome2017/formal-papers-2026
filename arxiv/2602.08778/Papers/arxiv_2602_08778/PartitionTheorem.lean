module

public import Papers.arxiv_2602_08778.HardyLikeStep
public import PaperLib.SetTheory.Ordinal.KetonenSolovayLargeness

import Mathlib.Tactic.NormNum

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Le Houérou, Ludovic Patey,
   "Partition theorems for Ketonen-Solovay largeness: Hardy-like version", arXiv:2602.08778
   (v2), https://arxiv.org/abs/2602.08778. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Partition Theorem and Pigeonhole Principles below $\varepsilon_0$ (`arxiv-2602.08778`, §2.2)

Formalization under standard Lean axioms of Subsection 2.2 ("Partition theorem") and Main
Theorem 1 (`thm:epsilon0-pigeonhole`) of Quentin Le Houérou and Ludovic Patey, *Partition
theorems for Ketonen–Solovay largeness: Hardy-like version* (`arXiv:2602.08778v2`).

## Main declarations

- `Papers.arxiv_2602_08778.setSucc`: the immediate successor function $h^A$ on a finite set
  $A \subseteq \mathbb{N}$ (`main.tex:466-468`).
- `Papers.arxiv_2602_08778.isKSAtMostLarge_iff_hardyLike_eq_none`: equivalence between at-most-
  $\alpha$-largeness of $A$ and undefinedness of $h^A_\alpha(\min A)$ (`main.tex:472-474`).
- `Papers.arxiv_2602_08778.epsilon0_pigeonhole`: **Main Theorem 1** (`thm:epsilon0-pigeonhole`,
  `main.tex:74-76, 483-485`), showing that if $B, C \subseteq \mathbb{N} \setminus \{0\}$ are at
  most $\beta$-large and at most $\gamma$-large ($\beta, \gamma < \varepsilon_0$), then $B \cup C$
  is at most $(\beta \oplus \gamma)$-large (along with sharpness witness
  `epsilon0_pigeonhole_zero_counterexample` at $0 \in B \cup C$).
- `Papers.arxiv_2602_08778.splitting_property`: splitting of $(\alpha \oplus \beta)$-large sets
  $X \subseteq \mathbb{N} \setminus \{0\}$ into ordered $\alpha$-large and $\beta$-large blocks
  (`thm:splitting-property`, `main.tex:501-503`; with sharpness witness
  `splitting_property_zero_counterexample`).
- `Papers.arxiv_2602_08778.pigeonhole_v1`, `Papers.arxiv_2602_08778.pigeonhole_v2`: the first
  and second pigeonhole principles for Ketonen–Solovay largeness below $\varepsilon_0$ on
  $X \subseteq \mathbb{N} \setminus \{0\}$ (`thm:pigeonhole-v1`, `thm:pigeonhole-v2`,
  `main.tex:513-526`; with sharpness witnesses `pigeonhole_v1_zero_counterexample` and
  `pigeonhole_v2_zero_counterexample`).
-/

public section

namespace Papers.arxiv_2602_08778

universe u

section SetSuccessor

/-- Immediate successor of `x` in a finite set `A ⊆ ℕ`: the minimum element of `{y ∈ A | x < y}`
when nonempty, and `x + 1` otherwise. -/
def setSucc (A : Finset ℕ) (x : ℕ) : ℕ :=
  if h : (A.filter (x < ·)).Nonempty then (A.filter (x < ·)).min' h else x + 1

/-- Unfolding `setSucc A x` when `{y ∈ A | x < y}` is nonempty. -/
theorem setSucc_eq_min'_filter {A : Finset ℕ} {x : ℕ} (h : (A.filter (x < ·)).Nonempty) :
    setSucc A x = (A.filter (x < ·)).min' h := by
  simp [setSucc, h]

/-- Every natural number is strictly less than its `setSucc A` image. -/
theorem self_lt_setSucc (A : Finset ℕ) (x : ℕ) : x < setSucc A x := by
  unfold setSucc
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · exact Nat.lt_succ_self x

/-- On `A.erase (A.max' hA)`, `setSucc A` is strictly increasing: `a < setSucc A a`. -/
theorem setSucc_gt_of_mem_erase {A : Finset ℕ} (hA : A.Nonempty) :
    ∀ a ∈ (A.erase (A.max' hA) : Set ℕ), a < setSucc A a :=
  fun a _ ↦ self_lt_setSucc A a

/-- If `a ∈ A.erase (A.max' hA)`, then `setSucc A a ∈ A`. -/
theorem setSucc_mem_of_mem_erase {A : Finset ℕ} (hA : A.Nonempty) {a : ℕ}
    (ha : a ∈ (A.erase (A.max' hA) : Set ℕ)) :
    setSucc A a ∈ A := by
  obtain ⟨hne, haA⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp ha)
  have hlt : a < A.max' hA := lt_of_le_of_ne (Finset.le_max' A a haA) hne
  have hf : (A.filter (a < ·)).Nonempty :=
    ⟨A.max' hA, Finset.mem_filter.mpr ⟨Finset.max'_mem A hA, hlt⟩⟩
  rw [setSucc_eq_min'_filter hf]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hf)).1

private lemma setSucc_le_of_lt {A : Finset ℕ} {x y : ℕ} (hy : y ∈ A) (hxy : x < y) :
    setSucc A x ≤ y := by
  have hf : (A.filter (x < ·)).Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩⟩
  rw [setSucc_eq_min'_filter hf]
  exact Finset.min'_le _ y (Finset.mem_filter.mpr ⟨hy, hxy⟩)

/-- `setSucc A` is strictly monotone on `A`. -/
theorem strictMonoOn_setSucc (A : Finset ℕ) : StrictMonoOn (setSucc A) (A : Set ℕ) := by
  intro x _ y hy hxy
  exact (setSucc_le_of_lt hy hxy).trans_lt (self_lt_setSucc A y)

/-- `setSucc A` is strictly monotone on `A.erase (A.max' hA)`. -/
theorem strictMonoOn_setSucc_erase {A : Finset ℕ} (hA : A.Nonempty) :
    StrictMonoOn (setSucc A) (A.erase (A.max' hA) : Set ℕ) :=
  fun _ hx _ hy hxy ↦ strictMonoOn_setSucc A
    (Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp hx)))
    (Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp hy))) hxy

private lemma filter_min'_lt_eq_erase {A : Finset ℕ} (hA : A.Nonempty) :
    A.filter (A.min' hA < ·) = A.erase (A.min' hA) := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_erase]
  refine ⟨fun ⟨hzA, hlt⟩ ↦ ⟨hlt.ne', hzA⟩, fun ⟨hne, hzA⟩ ↦ ⟨hzA, ?_⟩⟩
  exact lt_of_le_of_ne (Finset.min'_le A z hzA) (Ne.symm hne)

/-- When `2 ≤ A.card`, `setSucc A (A.min' hA)` equals the minimum of `A.erase (A.min' hA)`. -/
theorem setSucc_min'_eq {A : Finset ℕ} (hA : A.Nonempty) (hcard : 2 ≤ A.card) :
    setSucc A (A.min' hA) =
      (A.erase (A.min' hA)).min'
        (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.min'_mem A hA)]; omega)) := by
  have hA' : (A.erase (A.min' hA)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.min'_mem A hA)]; omega)
  have hf : (A.filter (A.min' hA < ·)).Nonempty := by
    rwa [filter_min'_lt_eq_erase hA]
  rw [setSucc_eq_min'_filter hf]
  simp only [filter_min'_lt_eq_erase hA]

end SetSuccessor

section AtMostLargeCorrespondence

private lemma max'_erase_min'_eq {A : Finset ℕ} (hA : A.Nonempty)
    (hA' : (A.erase (A.min' hA)).Nonempty) :
    (A.erase (A.min' hA)).max' hA' = A.max' hA := by
  apply le_antisymm
  · exact Finset.max'_le _ _ _ fun z hz ↦ Finset.le_max' A z (Finset.mem_of_mem_erase hz)
  · obtain ⟨y, hy⟩ := hA'
    obtain ⟨hne, hyA⟩ := Finset.mem_erase.mp hy
    have hlt : A.min' hA < A.max' hA :=
      (lt_of_le_of_ne (Finset.min'_le A y hyA) (Ne.symm hne)).trans_le (Finset.le_max' A y hyA)
    exact Finset.le_max' _ _ (Finset.mem_erase.mpr ⟨hlt.ne', Finset.max'_mem A hA⟩)

private lemma setSucc_erase_min'_eq {A : Finset ℕ} (hA : A.Nonempty) {z : ℕ}
    (hz : A.min' hA < z) :
    setSucc (A.erase (A.min' hA)) z = setSucc A z := by
  have hfilt : (A.erase (A.min' hA)).filter (z < ·) = A.filter (z < ·) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase]
    refine ⟨fun ⟨⟨_, hwA⟩, hzw⟩ ↦ ⟨hwA, hzw⟩, fun ⟨hwA, hzw⟩ ↦ ⟨⟨(hz.trans hzw).ne', hwA⟩, hzw⟩⟩
  simp only [setSucc, hfilt]

private lemma hardyLike_erase_min'_eq {A : Finset ℕ} (hA : A.Nonempty)
    (hA' : (A.erase (A.min' hA)).Nonempty) (β : Ordinal.{u}) {y : ℕ}
    (hy : A.min' hA < y) :
    hardyLike (setSucc (A.erase (A.min' hA)))
      ((A.erase (A.min' hA)).erase ((A.erase (A.min' hA)).max' hA') : Set ℕ) β y =
    hardyLike (setSucc A) (A.erase (A.max' hA) : Set ℕ) β y := by
  induction β using WellFoundedLT.induction generalizing y with
  | ind β ih =>
    rcases eq_or_lt_of_le (zero_le (a := β)) with rfl | hβ0
    · simp
    · by_cases hβ : β < Ordinal.epsilon.{u} 0
      · have hmax := max'_erase_min'_eq hA hA'
        have hmem_iff : y ∈ ((A.erase (A.min' hA)).erase
            ((A.erase (A.min' hA)).max' hA') : Set ℕ) ↔
            y ∈ (A.erase (A.max' hA) : Set ℕ) := by
          rw [hmax]
          simp only [Finset.mem_coe, Finset.mem_erase, hy.ne', ne_eq, not_false_eq_true, true_and]
        classical
        rw [hardyLike_of_pos hβ0 hβ y, hardyLike_of_pos hβ0 hβ y]
        by_cases hyD : y ∈ (A.erase (A.max' hA) : Set ℕ)
        · have hyD' : y ∈ ((A.erase (A.min' hA)).erase
              ((A.erase (A.min' hA)).max' hA') : Set ℕ) := hmem_iff.mpr hyD
          simp only [hyD, hyD', ↓reduceIte, setSucc_erase_min'_eq hA hy]
          exact ih (Ordinal.ksFundSeq β y) (Ordinal.ksFundSeq_lt hβ0 hβ y)
            (hy.trans (self_lt_setSucc A y))
        · have hyD' : y ∉ ((A.erase (A.min' hA)).erase
              ((A.erase (A.min' hA)).max' hA') : Set ℕ) := by rwa [hmem_iff]
          simp only [hyD, hyD', ↓reduceIte]
      · simp [not_lt.mp hβ]

/-- Correspondence between Ketonen–Solovay at-most-$\alpha$-largeness and the Hardy-like
hierarchy: for $0 < \alpha < \varepsilon_0$ and nonempty $A \subseteq_{\mathrm{fin}} \mathbb{N}$,
$A$ is at most $\alpha$-large if and only if $h^A_\alpha(\min A)$ is undefined (`none`). -/
theorem isKSAtMostLarge_iff_hardyLike_eq_none {α : Ordinal.{u}}
    (hα0 : 0 < α) (hα : α < Ordinal.epsilon.{u} 0) {A : Finset ℕ} (hA : A.Nonempty) :
    Finset.IsKSAtMostLarge α A ↔
      hardyLike (setSucc A) (A.erase (A.max' hA) : Set ℕ) α (A.min' hA) = none := by
  induction α using WellFoundedLT.induction generalizing A with
  | ind α ih =>
    have hAtMost : Finset.IsKSAtMostLarge α A ↔ Finset.ksEval α (A.erase (A.max' hA)) ≠ 0 := by
      simp only [Finset.isKSAtMostLarge_iff, Finset.isKSLarge_iff]
      exact ⟨fun h ↦ h hA, fun h _ ↦ h⟩
    rw [hAtMost]
    by_cases hcard : A.card ≤ 1
    · have hcard1 : A.card = 1 := le_antisymm hcard (Finset.card_pos.mpr hA)
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
      simp only [Finset.max'_singleton, Finset.erase_singleton, Finset.ksEval_empty,
        Finset.min'_singleton, Finset.coe_empty]
      rw [hardyLike_eq_none_of_notMem hα0 (Set.notMem_empty a)]
      simp [hα0.ne']
    · push Not at hcard
      have hcard2 : 2 ≤ A.card := hcard
      set x₀ := A.min' hA
      set m := A.max' hA
      set A' := A.erase x₀
      have hA' : A'.Nonempty := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem (Finset.min'_mem A hA)]; omega)
      have hx₀_lt_m : x₀ < m := by
        obtain ⟨y, hy⟩ := hA'
        obtain ⟨hne, hyA⟩ := Finset.mem_erase.mp hy
        exact (lt_of_le_of_ne (Finset.min'_le A y hyA) (Ne.symm hne)).trans_le
          (Finset.le_max' A y hyA)
      have hx₀_mem_D : x₀ ∈ (A.erase m : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx₀_lt_m.ne, Finset.min'_mem A hA⟩)
      have herase_eq : A.erase m = insert x₀ (A'.erase (A'.max' hA')) := by
        rw [max'_erase_min'_eq hA hA']
        ext z
        simp only [A', m, Finset.mem_erase, Finset.mem_insert]
        grind
      have hx₀_lt_erase : ∀ y ∈ A'.erase (A'.max' hA'), x₀ < y := by
        intro y hy
        obtain ⟨hne, hyA⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_erase hy)
        exact lt_of_le_of_ne (Finset.min'_le A y hyA) (Ne.symm hne)
      rw [hardyLike_of_pos_of_mem hα0 hα hx₀_mem_D, setSucc_min'_eq hA hcard2]
      have hrew := hardyLike_erase_min'_eq hA hA' (Ordinal.ksFundSeq α x₀)
        (lt_of_le_of_ne (Finset.min'_le A _ (Finset.mem_of_mem_erase (Finset.min'_mem A' hA')))
          (Ne.symm (Finset.ne_of_mem_erase (Finset.min'_mem A' hA'))))
      have hgoal : hardyLike (setSucc A) (A.erase m : Set ℕ) (α.ksFundSeq x₀)
          ((A.erase (A.min' hA)).min' _) =
          hardyLike (setSucc (A.erase (A.min' hA)))
            ((A.erase (A.min' hA)).erase ((A.erase (A.min' hA)).max' hA') : Set ℕ)
            (α.ksFundSeq x₀) (A'.min' hA') := hrew.symm
      rw [hgoal, herase_eq, Finset.ksEval_insert_of_lt hx₀_lt_erase]
      rcases eq_or_lt_of_le (zero_le (a := Ordinal.ksFundSeq α x₀)) with hks0 | hks_pos
      · rw [← hks0, Finset.ksEval_zero, hardyLike_zero]
        simp
      · have hih := ih (Ordinal.ksFundSeq α x₀) (Ordinal.ksFundSeq_lt hα0 hα x₀)
          hks_pos (Ordinal.ksFundSeq_lt_epsilon0 hα x₀) hA'
        simp only [Finset.isKSAtMostLarge_iff, Finset.isKSLarge_iff] at hih
        exact ⟨fun h ↦ hih.mp fun _ ↦ h, fun h ↦ hih.mpr h hA'⟩

end AtMostLargeCorrespondence

section Epsilon0Pigeonhole

private lemma nadd_lt_epsilon0 {α β : Ordinal.{u}}
    (hα : α < Ordinal.epsilon.{u} 0) (hβ : β < Ordinal.epsilon.{u} 0) :
    Ordinal.nadd α β < Ordinal.epsilon.{u} 0 := by
  rw [← Ordinal.omega0_opow_epsilon 0] at hα hβ ⊢
  exact Ordinal.nadd_lt_omega0_opow hα hβ

private lemma filter_cons_of_lt_max {S : Finset ℕ} {M x : ℕ} {t : List ℕ}
    (hxM : x < M) (hxt : ∀ z ∈ t, x < z) :
    (S.filter (fun z ↦ z ∈ x :: t ∧ z < M) =
      if x ∈ S then insert x (S.filter (fun z ↦ z ∈ t ∧ z < M))
      else S.filter (fun z ↦ z ∈ t ∧ z < M)) := by
  split_ifs with hxS
  · ext z
    simp only [Finset.mem_filter, List.mem_cons, Finset.mem_insert]
    grind
  · ext z
    simp only [Finset.mem_filter, List.mem_cons]
    grind

private lemma ksEval_le_of_ksStep :
    ∀ (Z : Finset ℕ) {β α : Ordinal.{u}},
      β < Ordinal.epsilon.{u} 0 → α ≤ β → (∀ z ∈ Z, 1 ≤ z) →
      (∀ z ∈ Z, Ordinal.KSStep β z α) →
      Finset.ksEval α Z ≤ Finset.ksEval β Z := by
  intro Z
  induction Z using Finset.strongInduction with
  | H Z ih =>
    intro β α hβ hαβ hZ1 hstep
    rcases eq_or_lt_of_le hαβ with rfl | hlt_αβ
    · exact le_rfl
    · rcases Z.eq_empty_or_nonempty with rfl | hZ
      · simpa using hlt_αβ.le
      · set z₀ := Z.min' hZ
        set Z' := Z.erase z₀
        have hZ'_sub : Z' ⊂ Z := Finset.erase_ssubset (Finset.min'_mem Z hZ)
        have hZ'1 : ∀ z ∈ Z', 1 ≤ z := fun z hz ↦ hZ1 z (Finset.mem_of_mem_erase hz)
        have hz₀_lt : ∀ z ∈ Z', z₀ < z := fun z hz ↦
          lt_of_le_of_ne (Finset.min'_le Z z (Finset.mem_of_mem_erase hz))
            (Ne.symm (Finset.ne_of_mem_erase hz))
        rw [Finset.ksEval_cons_min' hZ, Finset.ksEval_cons_min' hZ]
        have hstep0 := hstep z₀ (Finset.min'_mem Z hZ)
        cases hstep0 with
        | refl => exact (hlt_αβ.ne rfl).elim
        | @step _ _ _ hstep0' =>
          have hβ'_eps : Ordinal.ksFundSeq β z₀ < Ordinal.epsilon.{u} 0 :=
            Ordinal.ksFundSeq_lt_epsilon0 hβ z₀
          have hstep0'' : Ordinal.KSStep (Ordinal.ksFundSeq β z₀) z₀ (Ordinal.ksFundSeq α z₀) :=
            hstep0'.trans (Ordinal.KSStep.step (Ordinal.KSStep.refl _ z₀))
          refine ih Z' hZ'_sub hβ'_eps (hstep0''.le hβ'_eps) hZ'1 fun z hz ↦ ?_
          exact Ordinal.KSStep.mono_index hβ'_eps
            (hZ1 z₀ (Finset.min'_mem Z hZ)) (hz₀_lt z hz).le hstep0''

private lemma epsilon0_pigeonhole_aux {B C : Finset ℕ} (hBC : (B ∪ C).Nonempty)
    (hB0 : ∀ x ∈ B, 0 < x) (hC0 : ∀ x ∈ C, 0 < x) :
    ∀ (l : List ℕ) (hl_ne : l ≠ []) (β' γ' : Ordinal.{u}),
      (∀ z ∈ l, z ∈ B ∪ C) →
      (∀ z ∈ B ∪ C, l.head hl_ne ≤ z → z ∈ l) →
      l.Pairwise (· < ·) →
      β' < Ordinal.epsilon.{u} 0 →
      γ' < Ordinal.epsilon.{u} 0 →
      (∀ (hBne : B.Nonempty), (∃ z ∈ l, z ∈ B) →
        0 < Finset.ksEval β' (B.filter (fun z ↦ z ∈ l ∧ z < B.max' hBne))) →
      (∀ (hCne : C.Nonempty), (∃ z ∈ l, z ∈ C) →
        0 < Finset.ksEval γ' (C.filter (fun z ↦ z ∈ l ∧ z < C.max' hCne))) →
      hardyLike (setSucc (B ∪ C)) ((B ∪ C).erase ((B ∪ C).max' hBC) : Set ℕ)
        (Ordinal.nadd β' γ') (l.head hl_ne) = none := by
  set M := (B ∪ C).max' hBC
  set D := ((B ∪ C).erase M : Set ℕ)
  have hmono := strictMonoOn_setSucc_erase hBC
  have hgt := setSucc_gt_of_mem_erase hBC
  intro l
  induction l with
  | nil => intro hl_ne; exact (hl_ne rfl).elim
  | cons x t ih =>
    cases t with
    | nil =>
      intro _ β' γ' hl_mem hl_suf _ _ _ hremB hremC
      have hMx : M = x := by
        have hMmem := hl_suf M (Finset.max'_mem (B ∪ C) hBC)
          (Finset.le_max' (B ∪ C) x (by grind))
        simp only [List.mem_singleton] at hMmem
        exact hMmem
      have hpos : 0 < Ordinal.nadd β' γ' := by
        rcases Finset.mem_union.mp (hl_mem x List.mem_cons_self) with hxB | hxC
        · have hBne : B.Nonempty := ⟨x, hxB⟩
          have h1 := hremB hBne ⟨x, List.mem_cons_self, hxB⟩
          have hfilt : B.filter (fun z ↦ z ∈ [x] ∧ z < B.max' hBne) = ∅ := by
            ext z
            simp only [Finset.mem_filter, List.mem_singleton, Finset.notMem_empty, iff_false,
              not_and]
            intro hzB hzx
            subst hzx
            have hle : B.max' hBne ≤ z :=
              hMx ▸ Finset.le_max' (B ∪ C) _ (Finset.mem_union_left C (Finset.max'_mem B hBne))
            omega
          rw [hfilt, Finset.ksEval_empty] at h1
          exact Ordinal.nadd_pos_iff.mpr (Or.inl h1)
        · have hCne : C.Nonempty := ⟨x, hxC⟩
          have h1 := hremC hCne ⟨x, List.mem_cons_self, hxC⟩
          have hfilt : C.filter (fun z ↦ z ∈ [x] ∧ z < C.max' hCne) = ∅ := by
            ext z
            simp only [Finset.mem_filter, List.mem_singleton, Finset.notMem_empty, iff_false,
              not_and]
            intro hzC hzx
            subst hzx
            have hle : C.max' hCne ≤ z :=
              hMx ▸ Finset.le_max' (B ∪ C) _ (Finset.mem_union_right B (Finset.max'_mem C hCne))
            omega
          rw [hfilt, Finset.ksEval_empty] at h1
          exact Ordinal.nadd_pos_iff.mpr (Or.inr h1)
      have hxD : x ∉ D := by simp [D, hMx]
      exact hardyLike_eq_none_of_notMem hpos hxD
    | cons y t' =>
      intro _ β' γ' hl_mem hl_suf hl_pair hβ' hγ' hremB hremC
      have hxy : x < y := (List.pairwise_cons.mp hl_pair).1 y List.mem_cons_self
      have hyBC : y ∈ B ∪ C := hl_mem y (by simp)
      have hxBC : x ∈ B ∪ C := hl_mem x List.mem_cons_self
      have hxM : x < M := hxy.trans_le (Finset.le_max' (B ∪ C) y hyBC)
      have hxD : x ∈ D := Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxM.ne, hxBC⟩)
      have hxt : ∀ z ∈ y :: t', x < z := (List.pairwise_cons.mp hl_pair).1
      have hx_pos : 0 < x := by
        rcases Finset.mem_union.mp hxBC with hxB | hxC
        · exact hB0 x hxB
        · exact hC0 x hxC
      have hsucc_x : setSucc (B ∪ C) x = y := by
        apply le_antisymm (setSucc_le_of_lt hyBC hxy)
        have hmem_succ := hl_suf (setSucc (B ∪ C) x) (setSucc_mem_of_mem_erase hBC hxD)
          (self_lt_setSucc (B ∪ C) x).le
        rcases List.mem_cons.mp hmem_succ with heq | hmem_tail
        · exact ((self_lt_setSucc (B ∪ C) x).ne' heq).elim
        · rcases List.mem_cons.mp hmem_tail with heq' | ht'
          · exact heq'.symm.le
          · exact ((List.pairwise_cons.mp (List.pairwise_cons.mp hl_pair).2).1 _ ht').le
      have hl'_mem : ∀ z ∈ y :: t', z ∈ B ∪ C := fun z hz ↦ hl_mem z (List.mem_cons_of_mem x hz)
      have hl'_suf : ∀ z ∈ B ∪ C, y ≤ z → z ∈ y :: t' := by
        intro z hz hyz
        rcases List.mem_cons.mp (hl_suf z hz (hxy.le.trans hyz)) with rfl | hmem_tail
        · omega
        · exact hmem_tail
      have hl'_pair : (y :: t').Pairwise (· < ·) := (List.pairwise_cons.mp hl_pair).2
      by_contra hne
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hne
      by_cases hxB : x ∈ B
      · have hBne : B.Nonempty := ⟨x, hxB⟩
        have heval_x := hremB hBne ⟨x, List.mem_cons_self, hxB⟩
        have hβ'0 : 0 < β' := by
          rcases eq_or_lt_of_le (zero_le (a := β')) with rfl | hp
          · simp at heval_x
          · exact hp
        have hremB' : ∀ (hBne' : B.Nonempty), (∃ z ∈ y :: t', z ∈ B) →
            0 < Finset.ksEval (Ordinal.ksFundSeq β' x)
              (B.filter (fun z ↦ z ∈ y :: t' ∧ z < B.max' hBne')) := by
          intro hBne' ⟨z₁, hz₁_mem, hz₁B⟩
          have hx_lt_MB : x < B.max' hBne' :=
            (hxt z₁ hz₁_mem).trans_le (Finset.le_max' B z₁ hz₁B)
          have h1 := hremB hBne' ⟨x, List.mem_cons_self, hxB⟩
          rw [filter_cons_of_lt_max hx_lt_MB hxt, ite_eq_left_iff.mpr fun h ↦ (h hxB).elim,
            Finset.ksEval_insert_of_lt (fun z hz ↦ hxt z (Finset.mem_filter.mp hz).2.1)] at h1
          exact h1
        have hremC' : ∀ (hCne' : C.Nonempty), (∃ z ∈ y :: t', z ∈ C) →
            0 < Finset.ksEval γ' (C.filter (fun z ↦ z ∈ y :: t' ∧ z < C.max' hCne')) := by
          intro hCne' ⟨z₁, hz₁_mem, hz₁C⟩
          have hx_lt_MC : x < C.max' hCne' :=
            (hxt z₁ hz₁_mem).trans_le (Finset.le_max' C z₁ hz₁C)
          have h1 := hremC hCne' ⟨z₁, List.mem_cons_of_mem x hz₁_mem, hz₁C⟩
          rw [filter_cons_of_lt_max hx_lt_MC hxt] at h1
          split_ifs at h1 with hxC
          · rw [Finset.ksEval_insert_of_lt (fun z hz ↦ hxt z (Finset.mem_filter.mp hz).2.1)] at h1
            have hγ'0 : 0 < γ' := by
              rcases eq_or_lt_of_le (zero_le (a := γ')) with rfl | hp
              · simp at h1
              · exact hp
            exact lt_of_lt_of_le h1
              (ksEval_le_of_ksStep _ hγ' (Ordinal.ksFundSeq_lt hγ'0 hγ' x).le
                (fun z hz ↦ hC0 z (Finset.mem_filter.mp hz).1)
                (fun z hz ↦ (Ordinal.KSStep.step (Ordinal.KSStep.refl (γ'.ksFundSeq z) z)).trans
                  (Ordinal.KSStep.mono_index (Ordinal.ksFundSeq_lt_epsilon0 hγ' z) hx_pos
                    (hxt z (Finset.mem_filter.mp hz).2.1).le
                    (Ordinal.KSStep.ksFundSeq_of_lt hγ' hx_pos
                      (hxt z (Finset.mem_filter.mp hz).2.1).le))))
          · exact h1
        obtain ⟨u, _, hu⟩ := hardyLike_nadd_one_step hmono hgt hγ' hβ'0 hβ' hx_pos hv
        rw [hsucc_x] at hu
        have hnone := ih (List.cons_ne_nil y t') (Ordinal.ksFundSeq β' x) γ'
          hl'_mem hl'_suf hl'_pair (Ordinal.ksFundSeq_lt_epsilon0 hβ' x) hγ' hremB' hremC'
        simp only [List.head_cons] at hnone
        change hardyLike (setSucc (B ∪ C)) D _ y = some u at hu
        rw [hnone] at hu
        cases hu
      · have hxC : x ∈ C := (Finset.mem_union.mp hxBC).resolve_left hxB
        have hCne : C.Nonempty := ⟨x, hxC⟩
        have hremB' : ∀ (hBne' : B.Nonempty), (∃ z ∈ y :: t', z ∈ B) →
            0 < Finset.ksEval β' (B.filter (fun z ↦ z ∈ y :: t' ∧ z < B.max' hBne')) := by
          intro hBne' ⟨z₁, hz₁_mem, hz₁B⟩
          have hx_lt_MB : x < B.max' hBne' :=
            (hxt z₁ hz₁_mem).trans_le (Finset.le_max' B z₁ hz₁B)
          have h1 := hremB hBne' ⟨z₁, List.mem_cons_of_mem x hz₁_mem, hz₁B⟩
          rw [filter_cons_of_lt_max hx_lt_MB hxt, ite_eq_right_iff.mpr fun h ↦ (hxB h).elim] at h1
          exact h1
        have hremC' : ∀ (hCne' : C.Nonempty), (∃ z ∈ y :: t', z ∈ C) →
            0 < Finset.ksEval (Ordinal.ksFundSeq γ' x)
              (C.filter (fun z ↦ z ∈ y :: t' ∧ z < C.max' hCne')) := by
          intro hCne' ⟨z₁, hz₁_mem, hz₁C⟩
          have hx_lt_MC : x < C.max' hCne' :=
            (hxt z₁ hz₁_mem).trans_le (Finset.le_max' C z₁ hz₁C)
          have h1 := hremC hCne' ⟨x, List.mem_cons_self, hxC⟩
          rw [filter_cons_of_lt_max hx_lt_MC hxt, ite_eq_left_iff.mpr fun h ↦ (h hxC).elim,
            Finset.ksEval_insert_of_lt (fun z hz ↦ hxt z (Finset.mem_filter.mp hz).2.1)] at h1
          exact h1
        have hremC_x : ∀ (hCne' : C.Nonempty),
            0 < Finset.ksEval γ' (C.filter (fun z ↦ z ∈ x :: y :: t' ∧ z < C.max' hCne')) :=
          fun hCne' ↦ hremC hCne' ⟨x, List.mem_cons_self, hxC⟩
        have hγ'0 : 0 < γ' := by
          have h1 := hremC_x hCne
          rcases eq_or_lt_of_le (zero_le (a := γ')) with rfl | hp
          · simp at h1
          · exact hp
        obtain ⟨u, _, hu⟩ := hardyLike_nadd_one_step hmono hgt hβ' hγ'0 hγ' hx_pos
          (by rwa [Ordinal.nadd_comm])
        rw [Ordinal.nadd_comm, hsucc_x] at hu
        have hnone := ih (List.cons_ne_nil y t') β' (Ordinal.ksFundSeq γ' x)
          hl'_mem hl'_suf hl'_pair hβ' (Ordinal.ksFundSeq_lt_epsilon0 hγ' x) hremB' hremC'
        simp only [List.head_cons] at hnone
        change hardyLike (setSucc (B ∪ C)) D _ y = some u at hu
        rw [hnone] at hu
        cases hu

/-- **Main Theorem 1** (`thm:epsilon0-pigeonhole` of Le Houérou–Patey): for ordinals
$\beta, \gamma < \varepsilon_0$ and finite sets $B, C \subseteq \mathbb{N} \setminus \{0\}$, if
$B$ is at most $\beta$-large and $C$ is at most $\gamma$-large, then $B \cup C$ is at most
$(\beta \oplus \gamma)$-large. -/
theorem epsilon0_pigeonhole {β γ : Ordinal.{u}}
    (hβ : β < Ordinal.epsilon.{u} 0) (hγ : γ < Ordinal.epsilon.{u} 0)
    {B C : Finset ℕ} (hB0 : ∀ x ∈ B, 0 < x) (hC0 : ∀ x ∈ C, 0 < x)
    (hB : Finset.IsKSAtMostLarge β B) (hC : Finset.IsKSAtMostLarge γ C) :
    Finset.IsKSAtMostLarge (Ordinal.nadd β γ) (B ∪ C) := by
  rcases (B ∪ C).eq_empty_or_nonempty with hemp | hBC
  · intro h; rw [hemp] at h; exact (Finset.not_nonempty_empty h).elim
  · have hβα_eps : Ordinal.nadd β γ < Ordinal.epsilon.{u} 0 := nadd_lt_epsilon0 hβ hγ
    have hβα0 : 0 < Ordinal.nadd β γ := by
      rcases Finset.mem_union.mp (Finset.max'_mem (B ∪ C) hBC) with hMB | hMC
      · have hBne : B.Nonempty := ⟨_, hMB⟩
        have hne0 := hB hBne
        have hβ0 : 0 < β := by
          rcases eq_or_lt_of_le (zero_le (a := β)) with rfl | hp
          · exact (hne0 (Finset.isKSLarge_zero _)).elim
          · exact hp
        exact Ordinal.nadd_pos_iff.mpr (Or.inl hβ0)
      · have hCne : C.Nonempty := ⟨_, hMC⟩
        have hne0 := hC hCne
        have hγ0 : 0 < γ := by
          rcases eq_or_lt_of_le (zero_le (a := γ)) with rfl | hp
          · exact (hne0 (Finset.isKSLarge_zero _)).elim
          · exact hp
        exact Ordinal.nadd_pos_iff.mpr (Or.inr hγ0)
    rw [isKSAtMostLarge_iff_hardyLike_eq_none hβα0 hβα_eps hBC]
    set l := (B ∪ C).sort (· ≤ ·)
    have hl_ne : l ≠ [] := by
      intro hemp
      obtain ⟨z, hz⟩ := hBC
      have hzl : z ∈ l := (Finset.mem_sort (· ≤ ·)).mpr hz
      rw [hemp] at hzl
      exact List.not_mem_nil hzl
    have hl_pair : l.Pairwise (· < ·) :=
      List.pairwise_iff_get.mpr fun i j hij ↦
        lt_of_le_of_ne ((List.pairwise_iff_get.mp ((B ∪ C).pairwise_sort (· ≤ ·))) i j hij)
          ((List.nodup_iff_injective_get.mp (Finset.sort_nodup (B ∪ C) (· ≤ ·))).ne hij.ne)
    have hhead_eq : l.head hl_ne = (B ∪ C).min' hBC := by
      apply le_antisymm
      · have hmin_mem : (B ∪ C).min' hBC ∈ l :=
          (Finset.mem_sort (· ≤ ·)).mpr (Finset.min'_mem (B ∪ C) hBC)
        rcases List.exists_cons_of_ne_nil hl_ne with ⟨a, t, hcons⟩
        simp only [hcons, List.head_cons]
        rw [hcons] at hmin_mem hl_pair
        rcases List.mem_cons.mp hmin_mem with rfl | hmem_t
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hl_pair).1 _ hmem_t).le
      · exact Finset.min'_le (B ∪ C) (l.head hl_ne)
          ((Finset.mem_sort (· ≤ ·)).mp (List.head_mem hl_ne))
    have hremB_init : ∀ (hBne : B.Nonempty), (∃ z ∈ l, z ∈ B) →
        0 < Finset.ksEval β (B.filter (fun z ↦ z ∈ l ∧ z < B.max' hBne)) := by
      intro hBne _
      have hfilt : B.filter (fun z ↦ z ∈ l ∧ z < B.max' hBne) = B.erase (B.max' hBne) := by
        ext z
        simp only [l, Finset.mem_filter, Finset.mem_sort, Finset.mem_union, Finset.mem_erase]
        refine ⟨fun ⟨hzB, _, hzM⟩ ↦ ⟨hzM.ne, hzB⟩, fun ⟨hne, hzB⟩ ↦ ⟨hzB, Or.inl hzB, ?_⟩⟩
        exact lt_of_le_of_ne (Finset.le_max' B z hzB) hne
      rw [hfilt]
      have hne0 := hB hBne
      rw [Finset.isKSLarge_iff] at hne0
      exact bot_lt_iff_ne_bot.mpr hne0
    have hremC_init : ∀ (hCne : C.Nonempty), (∃ z ∈ l, z ∈ C) →
        0 < Finset.ksEval γ (C.filter (fun z ↦ z ∈ l ∧ z < C.max' hCne)) := by
      intro hCne _
      have hfilt : C.filter (fun z ↦ z ∈ l ∧ z < C.max' hCne) = C.erase (C.max' hCne) := by
        ext z
        simp only [l, Finset.mem_filter, Finset.mem_sort, Finset.mem_union, Finset.mem_erase]
        refine ⟨fun ⟨hzC, _, hzM⟩ ↦ ⟨hzM.ne, hzC⟩, fun ⟨hne, hzC⟩ ↦ ⟨hzC, Or.inr hzC, ?_⟩⟩
        exact lt_of_le_of_ne (Finset.le_max' C z hzC) hne
      rw [hfilt]
      have hne0 := hC hCne
      rw [Finset.isKSLarge_iff] at hne0
      exact bot_lt_iff_ne_bot.mpr hne0
    rw [← hhead_eq]
    exact epsilon0_pigeonhole_aux hBC hB0 hC0 l hl_ne β γ
      (fun z hz ↦ (Finset.mem_sort (· ≤ ·)).mp hz)
      (fun z hz _ ↦ (Finset.mem_sort (· ≤ ·)).mpr hz)
      hl_pair hβ hγ hremB_init hremC_init

/-- Sharpness witness showing why `0 ∉ B ∪ C` is necessary in `epsilon0_pigeonhole`:
for $\beta = \omega^\omega$, $\gamma = \omega^3$, $B = \{0\}$, and $C = \{1, 2, 3, 4, 5\}$,
$B$ is at most $\beta$-large and $C$ is at most $\gamma$-large, yet
$B \cup C = \{0, 1, 2, 3, 4, 5\}$ is not at most $(\beta \oplus \gamma)$-large. -/
theorem epsilon0_pigeonhole_zero_counterexample :
    ∃ (β γ : Ordinal.{u}) (B C : Finset ℕ),
      β < Ordinal.epsilon.{u} 0 ∧ γ < Ordinal.epsilon.{u} 0 ∧
      Finset.IsKSAtMostLarge β B ∧ Finset.IsKSAtMostLarge γ C ∧
      ¬ Finset.IsKSAtMostLarge (Ordinal.nadd β γ) (B ∪ C) := by
  set β : Ordinal.{u} := (Ordinal.omega0 : Ordinal.{u}) ^ (Ordinal.omega0 : Ordinal.{u})
  set γ : Ordinal.{u} := (Ordinal.omega0 : Ordinal.{u}) ^ (3 : Ordinal.{u})
  have hω_eps : (Ordinal.omega0 : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
    Ordinal.omega0_lt_epsilon.{u} 0
  have h3_eq : (3 : Ordinal.{u}) = (Nat.cast 3 : Ordinal.{u}) := by simp
  have h3_eps : (3 : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
    h3_eq ▸ (Ordinal.natCast_lt_omega0 3).trans hω_eps
  have h2_eps : (2 : Ordinal.{u}) < Ordinal.epsilon.{u} 0 := by
    have : (2 : Ordinal.{u}) = (Nat.cast 2 : Ordinal.{u}) := by simp
    rw [this]; exact (Ordinal.natCast_lt_omega0 2).trans hω_eps
  have h1_eps : (1 : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
    Ordinal.one_lt_omega0.trans hω_eps
  have h0_eps : (0 : Ordinal.{u}) < Ordinal.epsilon.{u} 0 := Ordinal.epsilon_pos.{u} 0
  have hβ_eps : β < Ordinal.epsilon.{u} 0 := Ordinal.omega0_opow_lt_epsilon0 hω_eps
  have hγ_eps : γ < Ordinal.epsilon.{u} 0 := Ordinal.omega0_opow_lt_epsilon0 h3_eps
  refine ⟨β, γ, {0}, {1, 2, 3, 4, 5}, hβ_eps, hγ_eps, ?_, ?_, ?_⟩
  · have hβ0 : 0 < β := Ordinal.opow_pos _ Ordinal.omega0_pos
    intro hne hlarge
    have herase : ({0} : Finset ℕ).erase (({0} : Finset ℕ).max' (by decide)) = ∅ := by decide
    rw [herase] at hlarge
    exact Finset.not_isKSLarge_empty hβ0 hlarge
  · intro hne hlarge
    have herase : ({1, 2, 3, 4, 5} : Finset ℕ).erase
        (({1, 2, 3, 4, 5} : Finset ℕ).max' (by decide)) = {1, 2, 3, 4} := by decide
    rw [herase] at hlarge
    rw [Finset.isKSLarge_iff] at hlarge
    have h1 : Finset.ksEval γ {1, 2, 3, 4} =
        Finset.ksEval (Ordinal.ksFundSeq γ 1) {2, 3, 4} := by
      have : ({1, 2, 3, 4} : Finset ℕ) = insert 1 {2, 3, 4} := rfl
      rw [this, Finset.ksEval_insert_of_lt (by decide)]
    have hks1 : Ordinal.ksFundSeq γ 1 = (Ordinal.omega0 : Ordinal.{u}) ^ (2 : Ordinal.{u}) := by
      have h21 : (3 : Ordinal.{u}) = 2 + 1 := by norm_num
      rw [show γ = (Ordinal.omega0 : Ordinal.{u}) ^ (2 + 1 : Ordinal.{u}) by simp [γ, h21],
        Ordinal.ksFundSeq_opow_succ h2_eps 1]
      simp
    have h2 : Finset.ksEval ((Ordinal.omega0 : Ordinal.{u}) ^ (2 : Ordinal.{u})) {2, 3, 4} =
        Finset.ksEval (Ordinal.ksFundSeq ((Ordinal.omega0 : Ordinal.{u}) ^ (2 : Ordinal.{u})) 2)
          {3, 4} := by
      have : ({2, 3, 4} : Finset ℕ) = insert 2 {3, 4} := rfl
      rw [this, Finset.ksEval_insert_of_lt (by decide)]
    have hks2 : Ordinal.ksFundSeq ((Ordinal.omega0 : Ordinal.{u}) ^ (2 : Ordinal.{u})) 2 =
        Ordinal.omega0 + Ordinal.omega0 := by
      have h11 : (2 : Ordinal.{u}) = 1 + 1 := one_add_one_eq_two.symm
      rw [h11, Ordinal.ksFundSeq_opow_succ h1_eps 2, Ordinal.opow_one,
        show (Nat.cast 2 : Ordinal.{u}) = 1 + 1 from by norm_num, mul_add_one, mul_one]
    have hsep_ω : Ordinal.CNFSeparated (Ordinal.omega0.{u}) (Ordinal.omega0.{u}) := by
      refine Or.inr (Or.inr fun e₁ he₁ e₂ he₂ ↦ ?_)
      have h1_ω : (Ordinal.omega0.{u}) =
          (Ordinal.omega0.{u}) ^ (1 : Ordinal.{u}) * (Nat.cast 1 : Ordinal.{u}) := by simp
      rw [h1_ω, Ordinal.cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ Nat.one_ne_zero,
        Finset.mem_singleton] at he₁ he₂
      subst he₁; subst he₂; exact le_rfl
    have h3 : Finset.ksEval (Ordinal.omega0 + Ordinal.omega0) {3, 4} =
        Finset.ksEval (Ordinal.ksFundSeq (Ordinal.omega0 + Ordinal.omega0) 3) {4} := by
      have : ({3, 4} : Finset ℕ) = insert 3 {4} := rfl
      rw [this, Finset.ksEval_insert_of_lt (by decide)]
    have hks3 : Ordinal.ksFundSeq (Ordinal.omega0 + Ordinal.omega0) 3 =
        Ordinal.omega0 + (Nat.cast 3 : Ordinal.{u}) := by
      rw [Ordinal.ksFundSeq_of_cnfSeparated hω_eps hω_eps hsep_ω Ordinal.omega0_pos 3]
      have h01 : (Ordinal.omega0.{u}) = Ordinal.omega0.{u} ^ ((0 : Ordinal.{u}) + 1) := by simp
      rw [h01, Ordinal.ksFundSeq_opow_succ h0_eps 3, Ordinal.opow_zero, one_mul]
    have hsep_ω3 : Ordinal.CNFSeparated (Ordinal.omega0.{u}) (Nat.cast 3 : Ordinal.{u}) := by
      refine Or.inr (Or.inr fun e₁ _ e₂ he₂ ↦ ?_)
      have h3_op : (Nat.cast 3 : Ordinal.{u}) =
          (Ordinal.omega0.{u}) ^ (0 : Ordinal.{u}) * (Nat.cast 3 : Ordinal.{u}) := by simp
      rw [h3_op, Ordinal.cnfCoeff_omega0_opow_mul_natCast,
        Finsupp.support_single 0 (by decide : (3 : ℕ) ≠ 0),
        Finset.mem_singleton] at he₂
      subst he₂; exact zero_le (a := e₁)
    have h4 : Finset.ksEval (Ordinal.omega0 + (Nat.cast 3 : Ordinal.{u})) {4} =
        Ordinal.omega0 + (Nat.cast 2 : Ordinal.{u}) := by
      rw [Finset.ksEval_singleton,
        Ordinal.ksFundSeq_of_cnfSeparated hω_eps ((Ordinal.natCast_lt_omega0 3).trans hω_eps)
          hsep_ω3 (by norm_num) 4,
        show (Nat.cast 3 : Ordinal.{u}) = (Nat.cast 2 : Ordinal.{u}) + 1 from by norm_num,
        Ordinal.ksFundSeq_add_one ((Ordinal.natCast_lt_omega0 2).trans hω_eps) 4]
    rw [h1, hks1, h2, hks2, h3, hks3, h4] at hlarge
    have hpos : (0 : Ordinal.{u}) < Ordinal.omega0 + (Nat.cast 2 : Ordinal.{u}) :=
      lt_of_lt_of_le Ordinal.omega0_pos le_self_add
    exact hpos.ne' hlarge
  · intro hatmost
    have hunion : ({0} : Finset ℕ) ∪ {1, 2, 3, 4, 5} = {0, 1, 2, 3, 4, 5} := by decide
    rw [hunion] at hatmost
    have hne : ({0, 1, 2, 3, 4, 5} : Finset ℕ).Nonempty := by decide
    apply hatmost hne
    have herase : ({0, 1, 2, 3, 4, 5} : Finset ℕ).erase
        (({0, 1, 2, 3, 4, 5} : Finset ℕ).max' (by decide)) = {0, 1, 2, 3, 4} := by decide
    rw [herase]
    rw [Finset.isKSLarge_iff]
    have hsep : Ordinal.CNFSeparated β γ := by
      dsimp only [β, γ]
      refine Or.inr (Or.inr fun e₁ he₁ e₂ he₂ ↦ ?_)
      have h1 : (Ordinal.omega0 : Ordinal.{u}) ^ (Ordinal.omega0 : Ordinal.{u}) =
          (Ordinal.omega0 : Ordinal.{u}) ^ (Ordinal.omega0 : Ordinal.{u}) *
            (Nat.cast 1 : Ordinal.{u}) := by simp
      have h2 : (Ordinal.omega0 : Ordinal.{u}) ^ (3 : Ordinal.{u}) =
          (Ordinal.omega0 : Ordinal.{u}) ^ (3 : Ordinal.{u}) *
            (Nat.cast 1 : Ordinal.{u}) := by simp
      rw [h1, Ordinal.cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ Nat.one_ne_zero,
        Finset.mem_singleton] at he₁
      rw [h2, Ordinal.cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ Nat.one_ne_zero,
        Finset.mem_singleton] at he₂
      subst he₁; subst he₂
      exact (h3_eq ▸ Ordinal.natCast_lt_omega0 3).le
    have h0 : Finset.ksEval (Ordinal.nadd β γ) {0, 1, 2, 3, 4} =
        Finset.ksEval (Ordinal.ksFundSeq (Ordinal.nadd β γ) 0) {1, 2, 3, 4} := by
      have : ({0, 1, 2, 3, 4} : Finset ℕ) = insert 0 {1, 2, 3, 4} := rfl
      rw [this, Finset.ksEval_insert_of_lt (by decide)]
    have hks0 : Ordinal.ksFundSeq (Ordinal.nadd β γ) 0 = β := by
      rw [← Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep,
        Ordinal.ksFundSeq_of_cnfSeparated hβ_eps hγ_eps hsep
          (Ordinal.opow_pos _ Ordinal.omega0_pos) 0]
      have h21 : (3 : Ordinal.{u}) = 2 + 1 := by norm_num
      rw [show γ = (Ordinal.omega0 : Ordinal.{u}) ^ (2 + 1 : Ordinal.{u}) by simp [γ, h21],
        Ordinal.ksFundSeq_opow_succ h2_eps 0, Nat.cast_zero, mul_zero, add_zero]
    have h1 : Finset.ksEval β {1, 2, 3, 4} =
        Finset.ksEval (Ordinal.ksFundSeq β 1) {2, 3, 4} := by
      have : ({1, 2, 3, 4} : Finset ℕ) = insert 1 {2, 3, 4} := rfl
      rw [this, Finset.ksEval_insert_of_lt (by decide)]
    have hks1 : Ordinal.ksFundSeq β 1 = Ordinal.omega0 := by
      dsimp only [β]
      rw [Ordinal.ksFundSeq_opow_limit hω_eps Ordinal.isSuccLimit_omega0 1]
      have h01 : (Ordinal.omega0.{u}) = Ordinal.omega0.{u} ^ ((0 : Ordinal.{u}) + 1) := by simp
      rw [h01, Ordinal.ksFundSeq_opow_succ h0_eps 1]
      simp
    have h2 : Finset.ksEval (Ordinal.omega0.{u}) {2, 3, 4} =
        Finset.ksEval (Ordinal.ksFundSeq (Ordinal.omega0.{u}) 2) {3, 4} := by
      have : ({2, 3, 4} : Finset ℕ) = insert 2 {3, 4} := rfl
      rw [this, Finset.ksEval_insert_of_lt (by decide)]
    have hks2 : Ordinal.ksFundSeq (Ordinal.omega0.{u}) 2 = (Nat.cast 2 : Ordinal.{u}) := by
      have h01 : (Ordinal.omega0.{u}) = Ordinal.omega0.{u} ^ ((0 : Ordinal.{u}) + 1) := by simp
      rw [h01, Ordinal.ksFundSeq_opow_succ h0_eps 2, Ordinal.opow_zero, one_mul]
    have h3 : Finset.ksEval (Nat.cast 2 : Ordinal.{u}) {3, 4} =
        Finset.ksEval (Ordinal.ksFundSeq (Nat.cast 2 : Ordinal.{u}) 3) {4} := by
      have : ({3, 4} : Finset ℕ) = insert 3 {4} := rfl
      rw [this, Finset.ksEval_insert_of_lt (by decide)]
    have hks3 : Ordinal.ksFundSeq (Nat.cast 2 : Ordinal.{u}) 3 = 1 := by
      rw [show (Nat.cast 2 : Ordinal.{u}) = 1 + 1 from by norm_num,
        Ordinal.ksFundSeq_add_one h1_eps 3]
    rw [h0, hks0, h1, hks1, h2, hks2, h3, hks3, Finset.ksEval_singleton,
      show (1 : Ordinal.{u}) = (0 : Ordinal.{u}) + 1 from (zero_add 1).symm,
      Ordinal.ksFundSeq_add_one h0_eps 4]

end Epsilon0Pigeonhole

section SplittingAndPigeonholeCorollaries

private lemma not_isKSAtMostLarge_insert_of_gt {δ : Ordinal.{u}} {m : ℕ} {S : Finset ℕ}
    (hm : ∀ z ∈ S, z < m) (hS : Finset.IsKSLarge δ S) :
    ¬ Finset.IsKSAtMostLarge δ (insert m S) := by
  intro hat
  have hne : (insert m S).Nonempty := Finset.insert_nonempty _ _
  have hmax : (insert m S).max' hne = m := le_antisymm
    (Finset.max'_le _ _ _ fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hzS
      · exact le_rfl
      · exact (hm z hzS).le)
    (Finset.le_max' _ m (Finset.mem_insert_self _ _))
  have herase : (insert m S).erase ((insert m S).max' hne) = S := by
    rw [hmax]
    exact Finset.erase_insert fun hmem ↦ (hm m hmem).false
  have h1 := hat hne
  rw [herase] at h1
  exact h1 hS

private lemma isKSLarge_of_not_isKSAtMostLarge_insert {δ : Ordinal.{u}} {m : ℕ} {S : Finset ℕ}
    (hm : ∀ z ∈ S, z < m) (hnot : ¬ Finset.IsKSAtMostLarge δ (insert m S)) :
    Finset.IsKSLarge δ S := by
  by_contra hnl
  apply hnot
  intro hne hsub
  have hmax : (insert m S).max' hne = m := le_antisymm
    (Finset.max'_le _ _ _ fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hzS
      · exact le_rfl
      · exact (hm z hzS).le)
    (Finset.le_max' _ m (Finset.mem_insert_self _ _))
  have herase : (insert m S).erase ((insert m S).max' hne) = S := by
    rw [hmax]
    exact Finset.erase_insert fun hmem ↦ (hm m hmem).false
  rw [herase] at hsub
  exact hnl hsub

/-- Splitting property (`thm:splitting-property` of Le Houérou–Patey): for
$\alpha, \beta < \varepsilon_0$ and $X \subseteq_{\mathrm{fin}} \mathbb{N} \setminus \{0\}$, if
$X$ is $(\alpha \oplus \beta)$-large, then there exist $X_0, X_1 \subseteq X$ with
$X_0 < X_1$, $X_0$ $\alpha$-large, and $X_1$ $\beta$-large. -/
theorem splitting_property {α β : Ordinal.{u}}
    (hα : α < Ordinal.epsilon.{u} 0) (hβ : β < Ordinal.epsilon.{u} 0)
    {X : Finset ℕ} (hX_pos : ∀ x ∈ X, 0 < x)
    (hX : Finset.IsKSLarge (Ordinal.nadd α β) X) :
    ∃ X₀ X₁ : Finset ℕ, X₀ ⊆ X ∧ X₁ ⊆ X ∧ Finset.StrictBlockLT X₀ X₁ ∧
      Finset.IsKSLarge α X₀ ∧ Finset.IsKSLarge β X₁ := by
  classical
  rcases eq_or_lt_of_le (zero_le (a := α)) with rfl | hα0
  · refine ⟨∅, X, Finset.empty_subset X, Finset.Subset.rfl, Finset.strictBlockLT_empty_left X,
      Finset.isKSLarge_zero ∅, ?_⟩
    simpa [Ordinal.zero_nadd] using hX
  · have hβα0 : 0 < Ordinal.nadd α β := Ordinal.nadd_pos_iff.mpr (Or.inl hα0)
    have hXne : X.Nonempty := by
      rcases X.eq_empty_or_nonempty with rfl | hne
      · exact (Finset.not_isKSLarge_empty hβα0 hX).elim
      · exact hne
    set top := X.max' hXne + 1
    have htop_gt : ∀ z ∈ X, z < top := fun z hz ↦
      Nat.lt_succ_of_le (Finset.le_max' X z hz)
    have hX_α : Finset.IsKSLarge α X := by
      rcases eq_or_lt_of_le (zero_le (a := β)) with rfl | hβ0
      · simpa [Ordinal.nadd_zero] using hX
      · by_contra hnot
        have hat_α : Finset.IsKSAtMostLarge α X := fun _ hsub ↦
          hnot (Finset.IsKSLarge.mono_subset hα (Finset.erase_subset _ _) hsub)
        have hat_β : Finset.IsKSAtMostLarge β {top} := by
          intro hne' hsub
          have herase : ({top} : Finset ℕ).erase (({top} : Finset ℕ).max' hne') = ∅ := by
            have hmax : ({top} : Finset ℕ).max' hne' = top := Finset.max'_singleton top
            rw [hmax, Finset.erase_singleton]
          rw [herase] at hsub
          exact Finset.not_isKSLarge_empty hβ0 hsub
        have hat_sum := epsilon0_pigeonhole hα hβ hX_pos
          (fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; exact Nat.succ_pos _)
          hat_α hat_β
        have hunion_top : X ∪ {top} = insert top X := by
          ext z; simp [or_comm]
        rw [hunion_top] at hat_sum
        exact not_isKSAtMostLarge_insert_of_gt htop_gt hX hat_sum
    let S := X.filter (fun m ↦ Finset.IsKSLarge α (X.filter (· ≤ m)))
    have hSne : S.Nonempty := by
      refine ⟨X.max' hXne, Finset.mem_filter.mpr ⟨Finset.max'_mem X hXne, ?_⟩⟩
      have hfull : X.filter (· ≤ X.max' hXne) = X := by
        ext z; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact Finset.le_max' X z
      rwa [hfull]
    set m₀ := S.min' hSne
    obtain ⟨hm₀X, hX₀_large⟩ := Finset.mem_filter.mp (Finset.min'_mem S hSne)
    set X₀ := X.filter (· ≤ m₀)
    set X₁ := X.filter (m₀ < ·)
    have hX₀_sub : X₀ ⊆ X := Finset.filter_subset _ _
    have hX₁_sub : X₁ ⊆ X := Finset.filter_subset _ _
    have hblk : Finset.StrictBlockLT X₀ X₁ := fun a ha b hb ↦
      (Finset.mem_filter.mp ha).2.trans_lt (Finset.mem_filter.mp hb).2
    have hX₀_atmost : Finset.IsKSAtMostLarge α X₀ := by
      intro hX₀ne herase
      have hmax0 : X₀.max' hX₀ne = m₀ := le_antisymm
        (Finset.max'_le _ _ _ fun z hz ↦ (Finset.mem_filter.mp hz).2)
        (Finset.le_max' X₀ m₀ (Finset.mem_filter.mpr ⟨hm₀X, le_rfl⟩))
      rw [hmax0] at herase
      have herase_ne : (X₀.erase m₀).Nonempty := by
        rcases (X₀.erase m₀).eq_empty_or_nonempty with hemp | hne
        · rw [hemp] at herase; exact (Finset.not_isKSLarge_empty hα0 herase).elim
        · exact hne
      set m' := (X₀.erase m₀).max' herase_ne
      obtain ⟨hm'_ne, hm'_X₀⟩ := Finset.mem_erase.mp (Finset.max'_mem (X₀.erase m₀) herase_ne)
      obtain ⟨hm'_X, hm'_le⟩ := Finset.mem_filter.mp hm'_X₀
      have hm'_lt : m' < m₀ := lt_of_le_of_ne hm'_le hm'_ne
      have herase_sub : X₀.erase m₀ ⊆ X.filter (· ≤ m') := by
        intro z hz
        refine Finset.mem_filter.mpr ⟨hX₀_sub (Finset.mem_of_mem_erase hz), ?_⟩
        exact Finset.le_max' (X₀.erase m₀) z hz
      have hm'_S : m' ∈ S :=
        Finset.mem_filter.mpr ⟨hm'_X, Finset.IsKSLarge.mono_subset hα herase_sub herase⟩
      exact not_lt_of_ge (Finset.min'_le S m' hm'_S) hm'_lt
    have hunion : X₀ ∪ insert top X₁ = insert top X := by
      ext z
      dsimp only [X₀, X₁]
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
      by_cases hzm : z ≤ m₀
      · have hnotlt : ¬ m₀ < z := not_lt.mpr hzm
        simp only [hzm, hnotlt, and_true, and_false, or_false]
        tauto
      · have hlt : m₀ < z := lt_of_not_ge hzm
        simp only [hzm, hlt, and_false, and_true, false_or]
    have hnot_atmost_1 : ¬ Finset.IsKSAtMostLarge β (insert top X₁) := by
      intro hat1
      have hat_sum := epsilon0_pigeonhole hα hβ (fun z hz ↦ hX_pos z (hX₀_sub hz))
        (fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz₁
          · exact Nat.succ_pos _
          · exact hX_pos z (hX₁_sub hz₁)) hX₀_atmost hat1
      rw [hunion] at hat_sum
      exact not_isKSAtMostLarge_insert_of_gt htop_gt hX hat_sum
    have hX₁_large : Finset.IsKSLarge β X₁ :=
      isKSLarge_of_not_isKSAtMostLarge_insert (fun z hz ↦ htop_gt z (hX₁_sub hz)) hnot_atmost_1
    exact ⟨X₀, X₁, hX₀_sub, hX₁_sub, hblk, hX₀_large, hX₁_large⟩

/-- First pigeonhole principle (`thm:pigeonhole-v1` of Le Houérou–Patey): for
$\alpha, \beta < \varepsilon_0$, if $X = X_0 \cup X_1 \subseteq \mathbb{N} \setminus \{0\}$ is
$(\alpha \oplus \beta)$-large, then either $X_0 \setminus \{\max X_0\}$ is $\alpha$-large,
$X_1 \setminus \{\max X_1\}$ is $\beta$-large, or $X_0$ and $X_1$ are exactly $\alpha$-large
and exactly $\beta$-large respectively. -/
theorem pigeonhole_v1 {α β : Ordinal.{u}}
    (hα : α < Ordinal.epsilon.{u} 0) (hβ : β < Ordinal.epsilon.{u} 0)
    {X X₀ X₁ : Finset ℕ} (hX_pos : ∀ x ∈ X, 0 < x) (hXeq : X = X₀ ∪ X₁)
    (hX : Finset.IsKSLarge (Ordinal.nadd α β) X) :
    (∃ h₀ : X₀.Nonempty, Finset.IsKSLarge α (X₀.erase (X₀.max' h₀))) ∨
    (∃ h₁ : X₁.Nonempty, Finset.IsKSLarge β (X₁.erase (X₁.max' h₁))) ∨
    (Finset.IsKSExactLarge α X₀ ∧ Finset.IsKSExactLarge β X₁) := by
  by_cases hat0 : Finset.IsKSAtMostLarge α X₀
  · by_cases hat1 : Finset.IsKSAtMostLarge β X₁
    · right; right
      rcases X.eq_empty_or_nonempty with hemp | hXne
      · have hunion_empty : X₀ ∪ X₁ = ∅ := hXeq.symm.trans hemp
        obtain ⟨hX₀e, hX₁e⟩ := Finset.union_eq_empty.mp hunion_empty
        have hα0 : α = 0 := by
          by_contra hne
          rw [hemp] at hX
          exact Finset.not_isKSLarge_empty
            (Ordinal.nadd_pos_iff.mpr (Or.inl (bot_lt_iff_ne_bot.mpr hne))) hX
        have hβ0 : β = 0 := by
          by_contra hne
          rw [hemp] at hX
          exact Finset.not_isKSLarge_empty
            (Ordinal.nadd_pos_iff.mpr (Or.inr (bot_lt_iff_ne_bot.mpr hne))) hX
        subst hα0; subst hβ0; subst hX₀e; subst hX₁e
        exact ⟨⟨Finset.isKSLarge_zero ∅, hat0⟩, ⟨Finset.isKSLarge_zero ∅, hat1⟩⟩
      · set top := X.max' hXne + 1
        have htop_gt : ∀ z ∈ X, z < top := fun z hz ↦
          Nat.lt_succ_of_le (Finset.le_max' X z hz)
        have hX₀_sub : X₀ ⊆ X := hXeq ▸ Finset.subset_union_left
        have hX₁_sub : X₁ ⊆ X := hXeq ▸ Finset.subset_union_right
        have hX₁_large : Finset.IsKSLarge β X₁ := by
          refine isKSLarge_of_not_isKSAtMostLarge_insert
            (fun z hz ↦ htop_gt z (hX₁_sub hz)) fun hat1' ↦ ?_
          have hunion1 : X₀ ∪ insert top X₁ = insert top X := by
            rw [hXeq]; ext z; simp [or_comm]
          have hat_sum := epsilon0_pigeonhole hα hβ
            (fun z hz ↦ hX_pos z (hX₀_sub hz))
            (fun z hz ↦ by
              rcases Finset.mem_insert.mp hz with rfl | hz₁
              · exact Nat.succ_pos _
              · exact hX_pos z (hX₁_sub hz₁)) hat0 hat1'
          rw [hunion1] at hat_sum
          exact not_isKSAtMostLarge_insert_of_gt htop_gt hX hat_sum
        have hX₀_large : Finset.IsKSLarge α X₀ := by
          refine isKSLarge_of_not_isKSAtMostLarge_insert
            (fun z hz ↦ htop_gt z (hX₀_sub hz)) fun hat0' ↦ ?_
          have hunion0 : insert top X₀ ∪ X₁ = insert top X := by
            rw [hXeq]; ext z; simp
          have hat_sum := epsilon0_pigeonhole hα hβ
            (fun z hz ↦ by
              rcases Finset.mem_insert.mp hz with rfl | hz₀
              · exact Nat.succ_pos _
              · exact hX_pos z (hX₀_sub hz₀))
            (fun z hz ↦ hX_pos z (hX₁_sub hz)) hat0' hat1
          rw [hunion0] at hat_sum
          exact not_isKSAtMostLarge_insert_of_gt htop_gt hX hat_sum
        exact ⟨⟨hX₀_large, hat0⟩, ⟨hX₁_large, hat1⟩⟩
    · right; left
      rw [Finset.isKSAtMostLarge_iff] at hat1
      push Not at hat1
      exact hat1
  · left
    rw [Finset.isKSAtMostLarge_iff] at hat0
    push Not at hat0
    exact hat0

/-- Second pigeonhole principle (`thm:pigeonhole-v2` of Le Houérou–Patey): for
$\alpha, \beta < \varepsilon_0$, if
$X = (X_0 \cup X_1) \cup \{m\} \subseteq \mathbb{N} \setminus \{0\}$
is $(\alpha \oplus \beta)$-large with $m > X_0 \cup X_1$, then either $X_0$ is $\alpha$-large
or $X_1$ is $\beta$-large. -/
theorem pigeonhole_v2 {α β : Ordinal.{u}}
    (hα : α < Ordinal.epsilon.{u} 0) (hβ : β < Ordinal.epsilon.{u} 0)
    {X X₀ X₁ : Finset ℕ} (m : ℕ)
    (hX_pos : ∀ x ∈ X, 0 < x) (hm : ∀ x ∈ X₀ ∪ X₁, x < m)
    (hXeq : X = insert m (X₀ ∪ X₁))
    (hX : Finset.IsKSLarge (Ordinal.nadd α β) X) :
    Finset.IsKSLarge α X₀ ∨ Finset.IsKSLarge β X₁ := by
  have hXne : X.Nonempty := by rw [hXeq]; exact Finset.insert_nonempty _ _
  set top := X.max' hXne + 1
  have htop_gt : ∀ z ∈ X, z < top := fun z hz ↦ Nat.lt_succ_of_le (Finset.le_max' X z hz)
  have hX₀_sub : X₀ ⊆ X := by
    rw [hXeq]; exact Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have hX₁_sub : X₁ ⊆ X := by
    rw [hXeq]; exact Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have hunion : insert m X₀ ∪ insert top X₁ = insert top X := by
    rw [hXeq]
    ext z
    simp only [Finset.mem_union, Finset.mem_insert]
    grind
  by_cases hat0 : Finset.IsKSAtMostLarge α (insert m X₀)
  · right
    refine isKSLarge_of_not_isKSAtMostLarge_insert
      (fun z hz ↦ htop_gt z (hX₁_sub hz)) fun hat1 ↦ ?_
    have hat_sum := epsilon0_pigeonhole hα hβ
      (fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz₀
        · exact hX_pos z (by rw [hXeq]; exact Finset.mem_insert_self z (X₀ ∪ X₁))
        · exact hX_pos z (hX₀_sub hz₀))
      (fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz₁
        · exact Nat.succ_pos _
        · exact hX_pos z (hX₁_sub hz₁)) hat0 hat1
    rw [hunion] at hat_sum
    exact not_isKSAtMostLarge_insert_of_gt htop_gt hX hat_sum
  · left
    exact isKSLarge_of_not_isKSAtMostLarge_insert
      (fun z hz ↦ hm z (Finset.mem_union_left _ hz)) hat0

private lemma not_isKSLarge_omega0_opow_omega0_singleton_zero :
    ¬ Finset.IsKSLarge ((Ordinal.omega0 : Ordinal.{u}) ^ (Ordinal.omega0 : Ordinal.{u})) {0} := by
  have hksω0 : Ordinal.ksFundSeq (Ordinal.omega0.{u}) 0 = 0 := by
    have h01 : (Ordinal.omega0.{u}) = Ordinal.omega0.{u} ^ ((0 : Ordinal.{u}) + 1) := by simp
    rw [h01, Ordinal.ksFundSeq_opow_succ (Ordinal.epsilon_pos.{u} 0) 0, Nat.cast_zero, mul_zero]
  rw [Finset.isKSLarge_iff, Finset.ksEval_singleton,
    Ordinal.ksFundSeq_opow_limit (Ordinal.omega0_lt_epsilon.{u} 0) Ordinal.isSuccLimit_omega0 0,
    hksω0, Ordinal.opow_zero]
  exact one_ne_zero

private lemma not_isKSLarge_omega0_opow_omega0_123 :
    ¬ Finset.IsKSLarge
      ((Ordinal.omega0 : Ordinal.{u}) ^ (Ordinal.omega0 : Ordinal.{u})) {1, 2, 3} := by
  have hω_eps : (Ordinal.omega0 : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
    Ordinal.omega0_lt_epsilon.{u} 0
  have h1_eps : (1 : Ordinal.{u}) < Ordinal.epsilon.{u} 0 := Ordinal.one_lt_omega0.trans hω_eps
  have h0_eps : (0 : Ordinal.{u}) < Ordinal.epsilon.{u} 0 := Ordinal.epsilon_pos.{u} 0
  rw [Finset.isKSLarge_iff]
  have h1 : Finset.ksEval ((Ordinal.omega0 : Ordinal.{u}) ^ (Ordinal.omega0 : Ordinal.{u}))
      {1, 2, 3} = Finset.ksEval (Ordinal.ksFundSeq
        ((Ordinal.omega0 : Ordinal.{u}) ^ (Ordinal.omega0 : Ordinal.{u})) 1) {2, 3} := by
    have : ({1, 2, 3} : Finset ℕ) = insert 1 {2, 3} := rfl
    rw [this, Finset.ksEval_insert_of_lt (by decide)]
  have hks1 : Ordinal.ksFundSeq
      ((Ordinal.omega0 : Ordinal.{u}) ^ (Ordinal.omega0 : Ordinal.{u})) 1 = Ordinal.omega0 := by
    rw [Ordinal.ksFundSeq_opow_limit hω_eps Ordinal.isSuccLimit_omega0 1]
    have h01 : (Ordinal.omega0.{u}) = Ordinal.omega0.{u} ^ ((0 : Ordinal.{u}) + 1) := by simp
    rw [h01, Ordinal.ksFundSeq_opow_succ h0_eps 1]
    simp
  have h2 : Finset.ksEval (Ordinal.omega0.{u}) {2, 3} =
      Finset.ksEval (Ordinal.ksFundSeq (Ordinal.omega0.{u}) 2) {3} := by
    have : ({2, 3} : Finset ℕ) = insert 2 {3} := rfl
    rw [this, Finset.ksEval_insert_of_lt (by decide)]
  have hks2 : Ordinal.ksFundSeq (Ordinal.omega0.{u}) 2 = (Nat.cast 2 : Ordinal.{u}) := by
    have h01 : (Ordinal.omega0.{u}) = Ordinal.omega0.{u} ^ ((0 : Ordinal.{u}) + 1) := by simp
    rw [h01, Ordinal.ksFundSeq_opow_succ h0_eps 2, Ordinal.opow_zero, one_mul]
  rw [h1, hks1, h2, hks2, Finset.ksEval_singleton,
    show (Nat.cast 2 : Ordinal.{u}) = 1 + 1 from by norm_num,
    Ordinal.ksFundSeq_add_one h1_eps 3]
  exact one_ne_zero

private lemma zero_counterexample_base :
    ∃ α β : Ordinal.{u},
      α < Ordinal.epsilon.{u} 0 ∧ β < Ordinal.epsilon.{u} 0 ∧
      Finset.IsKSLarge (Ordinal.nadd α β) {0, 1, 2, 3, 4} ∧
      ¬ Finset.IsKSLarge α {0} ∧
      ¬ Finset.IsKSLarge α {1, 2, 3} ∧
      ¬ Finset.IsKSLarge β {1, 2, 3, 4} := by
  set α : Ordinal.{u} := (Ordinal.omega0 : Ordinal.{u}) ^ (Ordinal.omega0 : Ordinal.{u})
  set β : Ordinal.{u} := (Ordinal.omega0 : Ordinal.{u}) ^ (3 : Ordinal.{u})
  have hω_eps : (Ordinal.omega0 : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
    Ordinal.omega0_lt_epsilon.{u} 0
  have h3_eq : (3 : Ordinal.{u}) = (Nat.cast 3 : Ordinal.{u}) := by simp
  have h3_eps : (3 : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
    h3_eq ▸ (Ordinal.natCast_lt_omega0 3).trans hω_eps
  have h2_eps : (2 : Ordinal.{u}) < Ordinal.epsilon.{u} 0 := by
    have : (2 : Ordinal.{u}) = (Nat.cast 2 : Ordinal.{u}) := by simp
    rw [this]; exact (Ordinal.natCast_lt_omega0 2).trans hω_eps
  have h1_eps : (1 : Ordinal.{u}) < Ordinal.epsilon.{u} 0 := Ordinal.one_lt_omega0.trans hω_eps
  have h0_eps : (0 : Ordinal.{u}) < Ordinal.epsilon.{u} 0 := Ordinal.epsilon_pos.{u} 0
  have hα_eps : α < Ordinal.epsilon.{u} 0 := Ordinal.omega0_opow_lt_epsilon0 hω_eps
  have hβ_eps : β < Ordinal.epsilon.{u} 0 := Ordinal.omega0_opow_lt_epsilon0 h3_eps
  refine ⟨α, β, hα_eps, hβ_eps, ?_, not_isKSLarge_omega0_opow_omega0_singleton_zero,
    not_isKSLarge_omega0_opow_omega0_123, ?_⟩
  · rw [Finset.isKSLarge_iff]
    have hsep : Ordinal.CNFSeparated α β := by
      dsimp only [α, β]
      refine Or.inr (Or.inr fun e₁ he₁ e₂ he₂ ↦ ?_)
      have h1 : (Ordinal.omega0 : Ordinal.{u}) ^ (Ordinal.omega0 : Ordinal.{u}) =
          (Ordinal.omega0 : Ordinal.{u}) ^ (Ordinal.omega0 : Ordinal.{u}) *
            (Nat.cast 1 : Ordinal.{u}) := by simp
      have h2 : (Ordinal.omega0 : Ordinal.{u}) ^ (3 : Ordinal.{u}) =
          (Ordinal.omega0 : Ordinal.{u}) ^ (3 : Ordinal.{u}) *
            (Nat.cast 1 : Ordinal.{u}) := by simp
      rw [h1, Ordinal.cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ Nat.one_ne_zero,
        Finset.mem_singleton] at he₁
      rw [h2, Ordinal.cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ Nat.one_ne_zero,
        Finset.mem_singleton] at he₂
      subst he₁; subst he₂
      exact (h3_eq ▸ Ordinal.natCast_lt_omega0 3).le
    have h0 : Finset.ksEval (Ordinal.nadd α β) {0, 1, 2, 3, 4} =
        Finset.ksEval (Ordinal.ksFundSeq (Ordinal.nadd α β) 0) {1, 2, 3, 4} := by
      have : ({0, 1, 2, 3, 4} : Finset ℕ) = insert 0 {1, 2, 3, 4} := rfl
      rw [this, Finset.ksEval_insert_of_lt (by decide)]
    have hks0 : Ordinal.ksFundSeq (Ordinal.nadd α β) 0 = α := by
      rw [← Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep,
        Ordinal.ksFundSeq_of_cnfSeparated hα_eps hβ_eps hsep
          (Ordinal.opow_pos _ Ordinal.omega0_pos) 0]
      have h21 : (3 : Ordinal.{u}) = 2 + 1 := by norm_num
      rw [show β = (Ordinal.omega0 : Ordinal.{u}) ^ (2 + 1 : Ordinal.{u}) by simp [β, h21],
        Ordinal.ksFundSeq_opow_succ h2_eps 0, Nat.cast_zero, mul_zero, add_zero]
    have h1 : Finset.ksEval α {1, 2, 3, 4} =
        Finset.ksEval (Ordinal.ksFundSeq α 1) {2, 3, 4} := by
      have : ({1, 2, 3, 4} : Finset ℕ) = insert 1 {2, 3, 4} := rfl
      rw [this, Finset.ksEval_insert_of_lt (by decide)]
    have hks1 : Ordinal.ksFundSeq α 1 = Ordinal.omega0 := by
      dsimp only [α]
      rw [Ordinal.ksFundSeq_opow_limit hω_eps Ordinal.isSuccLimit_omega0 1]
      have h01 : (Ordinal.omega0.{u}) = Ordinal.omega0.{u} ^ ((0 : Ordinal.{u}) + 1) := by simp
      rw [h01, Ordinal.ksFundSeq_opow_succ h0_eps 1]
      simp
    have h2 : Finset.ksEval (Ordinal.omega0.{u}) {2, 3, 4} =
        Finset.ksEval (Ordinal.ksFundSeq (Ordinal.omega0.{u}) 2) {3, 4} := by
      have : ({2, 3, 4} : Finset ℕ) = insert 2 {3, 4} := rfl
      rw [this, Finset.ksEval_insert_of_lt (by decide)]
    have hks2 : Ordinal.ksFundSeq (Ordinal.omega0.{u}) 2 = (Nat.cast 2 : Ordinal.{u}) := by
      have h01 : (Ordinal.omega0.{u}) = Ordinal.omega0.{u} ^ ((0 : Ordinal.{u}) + 1) := by simp
      rw [h01, Ordinal.ksFundSeq_opow_succ h0_eps 2, Ordinal.opow_zero, one_mul]
    have h3 : Finset.ksEval (Nat.cast 2 : Ordinal.{u}) {3, 4} =
        Finset.ksEval (Ordinal.ksFundSeq (Nat.cast 2 : Ordinal.{u}) 3) {4} := by
      have : ({3, 4} : Finset ℕ) = insert 3 {4} := rfl
      rw [this, Finset.ksEval_insert_of_lt (by decide)]
    have hks3 : Ordinal.ksFundSeq (Nat.cast 2 : Ordinal.{u}) 3 = 1 := by
      rw [show (Nat.cast 2 : Ordinal.{u}) = 1 + 1 from by norm_num,
        Ordinal.ksFundSeq_add_one h1_eps 3]
    rw [h0, hks0, h1, hks1, h2, hks2, h3, hks3, Finset.ksEval_singleton,
      show (1 : Ordinal.{u}) = (0 : Ordinal.{u}) + 1 from (zero_add 1).symm,
      Ordinal.ksFundSeq_add_one h0_eps 4]
  · intro hlarge
    rw [Finset.isKSLarge_iff] at hlarge
    have h1 : Finset.ksEval β {1, 2, 3, 4} =
        Finset.ksEval (Ordinal.ksFundSeq β 1) {2, 3, 4} := by
      have : ({1, 2, 3, 4} : Finset ℕ) = insert 1 {2, 3, 4} := rfl
      rw [this, Finset.ksEval_insert_of_lt (by decide)]
    have hks1 : Ordinal.ksFundSeq β 1 = (Ordinal.omega0 : Ordinal.{u}) ^ (2 : Ordinal.{u}) := by
      have h21 : (3 : Ordinal.{u}) = 2 + 1 := by norm_num
      rw [show β = (Ordinal.omega0 : Ordinal.{u}) ^ (2 + 1 : Ordinal.{u}) by simp [β, h21],
        Ordinal.ksFundSeq_opow_succ h2_eps 1]
      simp
    have h2 : Finset.ksEval ((Ordinal.omega0 : Ordinal.{u}) ^ (2 : Ordinal.{u})) {2, 3, 4} =
        Finset.ksEval (Ordinal.ksFundSeq ((Ordinal.omega0 : Ordinal.{u}) ^ (2 : Ordinal.{u})) 2)
          {3, 4} := by
      have : ({2, 3, 4} : Finset ℕ) = insert 2 {3, 4} := rfl
      rw [this, Finset.ksEval_insert_of_lt (by decide)]
    have hks2 : Ordinal.ksFundSeq ((Ordinal.omega0 : Ordinal.{u}) ^ (2 : Ordinal.{u})) 2 =
        Ordinal.omega0 + Ordinal.omega0 := by
      have h11 : (2 : Ordinal.{u}) = 1 + 1 := one_add_one_eq_two.symm
      rw [h11, Ordinal.ksFundSeq_opow_succ h1_eps 2, Ordinal.opow_one,
        show (Nat.cast 2 : Ordinal.{u}) = 1 + 1 from by norm_num, mul_add_one, mul_one]
    have hsep_ω : Ordinal.CNFSeparated (Ordinal.omega0.{u}) (Ordinal.omega0.{u}) := by
      refine Or.inr (Or.inr fun e₁ he₁ e₂ he₂ ↦ ?_)
      have h1_ω : (Ordinal.omega0.{u}) =
          (Ordinal.omega0.{u}) ^ (1 : Ordinal.{u}) * (Nat.cast 1 : Ordinal.{u}) := by simp
      rw [h1_ω, Ordinal.cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ Nat.one_ne_zero,
        Finset.mem_singleton] at he₁ he₂
      subst he₁; subst he₂; exact le_rfl
    have h3 : Finset.ksEval (Ordinal.omega0 + Ordinal.omega0) {3, 4} =
        Finset.ksEval (Ordinal.ksFundSeq (Ordinal.omega0 + Ordinal.omega0) 3) {4} := by
      have : ({3, 4} : Finset ℕ) = insert 3 {4} := rfl
      rw [this, Finset.ksEval_insert_of_lt (by decide)]
    have hks3 : Ordinal.ksFundSeq (Ordinal.omega0 + Ordinal.omega0) 3 =
        Ordinal.omega0 + (Nat.cast 3 : Ordinal.{u}) := by
      rw [Ordinal.ksFundSeq_of_cnfSeparated hω_eps hω_eps hsep_ω Ordinal.omega0_pos 3]
      have h01 : (Ordinal.omega0.{u}) = Ordinal.omega0.{u} ^ ((0 : Ordinal.{u}) + 1) := by simp
      rw [h01, Ordinal.ksFundSeq_opow_succ h0_eps 3, Ordinal.opow_zero, one_mul]
    have hsep_ω3 : Ordinal.CNFSeparated (Ordinal.omega0.{u}) (Nat.cast 3 : Ordinal.{u}) := by
      refine Or.inr (Or.inr fun e₁ _ e₂ he₂ ↦ ?_)
      have h3_op : (Nat.cast 3 : Ordinal.{u}) =
          (Ordinal.omega0.{u}) ^ (0 : Ordinal.{u}) * (Nat.cast 3 : Ordinal.{u}) := by simp
      rw [h3_op, Ordinal.cnfCoeff_omega0_opow_mul_natCast,
        Finsupp.support_single 0 (by decide : (3 : ℕ) ≠ 0),
        Finset.mem_singleton] at he₂
      subst he₂; exact zero_le (a := e₁)
    have h4 : Finset.ksEval (Ordinal.omega0 + (Nat.cast 3 : Ordinal.{u})) {4} =
        Ordinal.omega0 + (Nat.cast 2 : Ordinal.{u}) := by
      rw [Finset.ksEval_singleton,
        Ordinal.ksFundSeq_of_cnfSeparated hω_eps ((Ordinal.natCast_lt_omega0 3).trans hω_eps)
          hsep_ω3 (by norm_num) 4,
        show (Nat.cast 3 : Ordinal.{u}) = (Nat.cast 2 : Ordinal.{u}) + 1 from by norm_num,
        Ordinal.ksFundSeq_add_one ((Ordinal.natCast_lt_omega0 2).trans hω_eps) 4]
    rw [h1, hks1, h2, hks2, h3, hks3, h4] at hlarge
    have hpos : (0 : Ordinal.{u}) < Ordinal.omega0 + (Nat.cast 2 : Ordinal.{u}) :=
      lt_of_lt_of_le Ordinal.omega0_pos le_self_add
    exact hpos.ne' hlarge

/-- Sharpness witness showing why `0 ∉ X` is necessary in `splitting_property`:
for $\alpha = \omega^\omega$, $\beta = \omega^3$, and $X = \{0, 1, 2, 3, 4\}$, $X$ is
$(\alpha \oplus \beta)$-large, yet no $X_0, X_1 \subseteq X$ with $X_0 < X_1$ makes $X_0$
$\alpha$-large and $X_1$ $\beta$-large. -/
theorem splitting_property_zero_counterexample :
    ∃ (α β : Ordinal.{u}) (X : Finset ℕ),
      α < Ordinal.epsilon.{u} 0 ∧ β < Ordinal.epsilon.{u} 0 ∧
      Finset.IsKSLarge (Ordinal.nadd α β) X ∧
      ¬ ∃ X₀ X₁ : Finset ℕ, X₀ ⊆ X ∧ X₁ ⊆ X ∧ Finset.StrictBlockLT X₀ X₁ ∧
        Finset.IsKSLarge α X₀ ∧ Finset.IsKSLarge β X₁ := by
  obtain ⟨α, β, hα, hβ, hX, hα0, hα123, hβ1234⟩ := zero_counterexample_base.{u}
  refine ⟨α, β, {0, 1, 2, 3, 4}, hα, hβ, hX, ?_⟩
  rintro ⟨X₀, X₁, hX₀, hX₁, hlt, hL₀, hL₁⟩
  have hα_pos : 0 < α := by
    by_contra h0
    push Not at h0
    rw [nonpos_iff_eq_zero] at h0
    subst h0
    exact hα0 (Finset.isKSLarge_zero {0})
  have hβ_pos : 0 < β := by
    by_contra h0
    push Not at h0
    rw [nonpos_iff_eq_zero] at h0
    subst h0
    exact hβ1234 (Finset.isKSLarge_zero {1, 2, 3, 4})
  have hX₀ne : X₀.Nonempty := by
    rcases X₀.eq_empty_or_nonempty with rfl | hne
    · exact (Finset.not_isKSLarge_empty hα_pos hL₀).elim
    · exact hne
  have hX₁ne : X₁.Nonempty := by
    rcases X₁.eq_empty_or_nonempty with rfl | hne
    · exact (Finset.not_isKSLarge_empty hβ_pos hL₁).elim
    · exact hne
  by_cases h0_mem : 0 ∈ X₀
  · have hX₀_ne_zero : X₀ ≠ {0} := fun heq ↦ hα0 (heq ▸ hL₀)
    obtain ⟨x, hxX₀, hx0⟩ : ∃ x ∈ X₀, x ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hX₀_ne_zero
      ext z
      exact ⟨fun hz ↦ Finset.mem_singleton.mpr (hall z hz),
        fun hz ↦ Finset.mem_singleton.mp hz ▸ h0_mem⟩
    have hX₁_sub : X₁ ⊆ {1, 2, 3, 4} := by
      intro y hy
      have hy01234 := hX₁ hy
      have hxy : x < y := hlt x hxX₀ y hy
      have hy_pos : 1 ≤ y := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy01234 ⊢
      omega
    exact hβ1234 (hL₁.mono_subset hβ hX₁_sub)
  · obtain ⟨y₁, hy₁⟩ := hX₁ne
    have hy₁_le : y₁ ≤ 4 := by
      have hm := hX₁ hy₁
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    have hX₀_sub : X₀ ⊆ {1, 2, 3} := by
      intro x hx
      have hx01234 := hX₀ hx
      have hxy : x < y₁ := hlt x hx y₁ hy₁
      have hx_ne0 : x ≠ 0 := fun h ↦ h0_mem (h ▸ hx)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx01234 ⊢
      omega
    exact hα123 (hL₀.mono_subset hα hX₀_sub)

/-- Sharpness witness showing why `0 ∉ X` is necessary in `pigeonhole_v1`:
for $\alpha = \omega^\omega$, $\beta = \omega^3$, $X_0 = \{0\}$, and $X_1 = \{1, 2, 3, 4\}$,
$X = X_0 \cup X_1$ is $(\alpha \oplus \beta)$-large, yet none of the three disjuncts of
`pigeonhole_v1` holds. -/
theorem pigeonhole_v1_zero_counterexample :
    ∃ (α β : Ordinal.{u}) (X X₀ X₁ : Finset ℕ),
      α < Ordinal.epsilon.{u} 0 ∧ β < Ordinal.epsilon.{u} 0 ∧
      X = X₀ ∪ X₁ ∧
      Finset.IsKSLarge (Ordinal.nadd α β) X ∧
      ¬ (Finset.IsKSLarge α X₀ ∨ Finset.IsKSLarge β X₁ ∨
        (Finset.IsKSExactLarge α X₀ ∧ Finset.IsKSExactLarge β X₁)) := by
  obtain ⟨α, β, hα, hβ, hX, hα0, _, hβ1234⟩ := zero_counterexample_base.{u}
  refine ⟨α, β, {0, 1, 2, 3, 4}, {0}, {1, 2, 3, 4}, hα, hβ, by decide, hX, ?_⟩
  rintro (h0 | h1 | ⟨hex0, _⟩)
  · exact hα0 h0
  · exact hβ1234 h1
  · rw [Finset.isKSExactLarge_iff] at hex0
    exact hα0 hex0.1

/-- Sharpness witness showing why `0 ∉ X` is necessary in `pigeonhole_v2`:
for $\alpha = \omega^\omega$, $\beta = \omega^3$, and
$X = \{0, 1, 2, 3, 4\} = \{4\} \cup (\{0\} \cup \{1, 2, 3\})$,
$X$ is $(\alpha \oplus \beta)$-large with $4 > \{0\} \cup \{1, 2, 3\}$, yet $\{0\}$ is not
$\alpha$-large and $\{1, 2, 3\}$ is not $\beta$-large. -/
theorem pigeonhole_v2_zero_counterexample :
    ∃ (α β : Ordinal.{u}) (X X₀ X₁ : Finset ℕ) (m : ℕ),
      α < Ordinal.epsilon.{u} 0 ∧ β < Ordinal.epsilon.{u} 0 ∧
      (∀ x ∈ X₀ ∪ X₁, x < m) ∧
      X = insert m (X₀ ∪ X₁) ∧
      Finset.IsKSLarge (Ordinal.nadd α β) X ∧
      ¬ (Finset.IsKSLarge α X₀ ∨ Finset.IsKSLarge β X₁) := by
  obtain ⟨α, β, hα, hβ, hX, hα0, _, hβ1234⟩ := zero_counterexample_base.{u}
  refine ⟨α, β, {0, 1, 2, 3, 4}, {0}, {1, 2, 3}, 4, hα, hβ, by decide, by decide, hX, ?_⟩
  rintro (h0 | h1)
  · exact hα0 h0
  · exact hβ1234 (h1.mono_subset hβ (by decide))

end SplittingAndPigeonholeCorollaries

end Papers.arxiv_2602_08778
