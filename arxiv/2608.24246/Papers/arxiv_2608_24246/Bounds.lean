module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Da-Jung Cho, Szilárd Zsolt Fazekas, Max
   Wiedenhöft, "Deterministic Bandwidth of Finite Languages", arXiv:2608.24246,
   https://arxiv.org/abs/2608.24246, DOI: https://doi.org/10.4204/EPTCS.451.7. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24246.Defs
public import Papers.arxiv_2608_24246.MinimalDFA
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Bounds on the DFA Bandwidth of Finite Languages

Formalization of Section 5 (*Bounds on the DFA bandwidth of finite languages*,
`main.tex:494-946`) of `arXiv:2608.24246`.

## Main definitions

* `maxWordLen`: maximum length $D = \max\{|w| \mid w \in L\}$ of words in a finite language `L`.
* `posLayer`: positional layer $H_i = \{\hat\delta(q_0, w) \mid |w| = i\}$ (`main.tex:553`).
* `posUpperBound`: position-unfolding upper bound
  $U(M, D) = \max_{1 \le i \le D}(h_{i-1} + h_i - 1)$ (`main.tex:558`).
* `positionUnfolding`: layered position-unfolding partial DFA $M'$ (`main.tex:581-612`).
* `residualBall`: radius-$\ell$ ball $B_\ell(p) = \{\hat\delta(p, x) \mid |x| \le \ell\}$
  (`main.tex:743-751`).
* `residualBallLowerBound`: residual-ball lower bound
  $\mathrm{LB}_{\mathrm{ball}}(M) = \max_{p \in Q,\, \ell \ge 1} \lceil(|B_\ell(p)| - 1)/\ell\rceil$
  (`main.tex:788-795`).
* `matchingAlphabet`, `matchingLang`, `matchingMinDFA`: the matching-bounds family
  $L_r = \{a_j b_j \mid 1 \le j \le r\}$ of Example 1 (`ex:1`, `main.tex:865-946`).

## Main results

* `dfaBandwidth_le_posUpperBound`: Theorem `thm:posupperbound` (`main.tex:549-567`) —
  $\mathrm{bw}_{\mathrm{DFA}}(L) \le U(L)$.
* `exists_isBandwidthDFALanguage_of_finite`: every finite language admits a $k$-BW-DFA for some
  $k \ge 1$.
* `residualBallLowerBound_le_dfaBandwidth`: Theorem `lem:residual-ball` (`main.tex:753-785`) —
  $\mathrm{LB}_{\mathrm{ball}}(L) \le \mathrm{bw}_{\mathrm{DFA}}(L)$.
* `bounds_gap_theorem`: Gap Theorem (`main.tex:809-817`) —
  $\mathrm{LB}_{\mathrm{ball}}(L) \le \mathrm{bw}_{\mathrm{DFA}}(L) \le U(L) \le
  1 + (2D - 1)\mathrm{LB}_{\mathrm{ball}}(L)$, together with the $2D$-approximation corollary
  `posUpperBound_le_two_mul_maxWordLen_mul_lowerBound` (`main.tex:863`).
* `matchingLang_bounds_eq`: Example 1 (`ex:1`, `main.tex:865-946`) —
  $U(L_r) = \mathrm{bw}_{\mathrm{DFA}}(L_r) = \mathrm{LB}_{\mathrm{ball}}(L_r) = r$
  for all $r \ge 1$.
-/

public section

namespace Papers.arxiv_2608_24246

/-! ## Maximum Word Length -/

/-- Maximum word length $D = \max \{|w| \mid w \in L\}$ of a language `L` (`main.tex:551`). -/
noncomputable def maxWordLen {α : Type*} (L : Language α) : ℕ :=
  sSup (List.length '' (L : Set (List α)))

theorem le_maxWordLen_of_mem {α : Type*} {L : Language α} (hfin : L.Finite)
    {w : List α} (hw : w ∈ L) : w.length ≤ maxWordLen L :=
  le_csSup (hfin.image List.length).bddAbove ⟨w, hw, rfl⟩

theorem exists_mem_length_eq_maxWordLen {α : Type*} {L : Language α} (hfin : L.Finite)
    (hne : L.Nonempty) : ∃ w ∈ L, w.length = maxWordLen L := by
  have hmem : maxWordLen L ∈ List.length '' (L : Set (List α)) :=
    Nat.sSup_mem (hne.image List.length) (hfin.image List.length).bddAbove
  obtain ⟨w, hw, hlen⟩ := hmem
  exact ⟨w, hw, hlen⟩

theorem maxWordLen_pos_of_exists_nonempty {α : Type*} {L : Language α} (hfin : L.Finite)
    (h : ∃ w ∈ L, w ≠ []) : 1 ≤ maxWordLen L := by
  obtain ⟨w, hw, hne⟩ := h
  have hpos : 1 ≤ w.length := List.length_pos_iff.mpr hne
  exact hpos.trans (le_maxWordLen_of_mem hfin hw)

theorem maxWordLen_eq_of_bdd {α : Type*} {L : Language α} {D : ℕ}
    (hle : ∀ w ∈ L, w.length ≤ D) (hex : ∃ w ∈ L, w.length = D) :
    maxWordLen L = D := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ?_ ?_
    · obtain ⟨w, hw, _⟩ := hex
      exact ⟨w.length, w, hw, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact hle w hw
  · obtain ⟨w, hw, hlen⟩ := hex
    have hbdd : BddAbove (List.length '' (L : Set (List α))) := by
      refine ⟨D, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact hle u hu
    exact hlen ▸ le_csSup hbdd ⟨w, hw, rfl⟩

/-! ## Positional Layers and Position-Unfolding Upper Bound -/

section UpperBound

variable {Q Q' α : Type*} [Fintype Q] [Fintype Q']

/-- Positional layer $H_i = \{\hat\delta(q_0, w) \mid w \in \Sigma^i,\, \hat\delta(q_0, w)
\text{ defined}\}$ (`main.tex:553`). -/
noncomputable def posLayer (M : PartialDFA Q α) (i : ℕ) : Finset Q := by
  classical
  exact Finset.univ.filter (fun q ↦ ∃ w : List α, w.length = i ∧ M.eval w = some q)

theorem mem_posLayer_iff (M : PartialDFA Q α) (i : ℕ) (q : Q) :
    q ∈ posLayer M i ↔ ∃ w : List α, w.length = i ∧ M.eval w = some q := by
  classical
  simp [posLayer]

@[simp]
theorem posLayer_zero (M : PartialDFA Q α) : posLayer M 0 = {M.start} := by
  ext q
  rw [mem_posLayer_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨w, hlen, hev⟩
    have hw : w = [] := List.eq_nil_of_length_eq_zero hlen
    subst hw
    simpa [PartialDFA.eval_nil] using hev.symm
  · rintro rfl
    exact ⟨[], rfl, rfl⟩

theorem card_posLayer_zero (M : PartialDFA Q α) : (posLayer M 0).card = 1 := by
  rw [posLayer_zero, Finset.card_singleton]

theorem posLayer_nonempty_of_le_maxWordLen {M : PartialDFA Q α} {L : Language α}
    (hML : M.accepts = L) (hfin : L.Finite) (hne : L.Nonempty)
    {i : ℕ} (hi : i ≤ maxWordLen L) : (posLayer M i).Nonempty := by
  obtain ⟨w, hwL, hwlen⟩ := exists_mem_length_eq_maxWordLen hfin hne
  have hwM : w ∈ M.accepts := hML.symm ▸ hwL
  have hsplit : w.take i ++ w.drop i = w := List.take_append_drop i w
  obtain ⟨q, hq⟩ := M.eval_ne_none_of_append_mem (hsplit.symm ▸ hwM)
  refine ⟨q, (mem_posLayer_iff M i q).mpr ⟨w.take i, ?_, hq⟩⟩
  rw [List.length_take, hwlen]
  omega

theorem posLayer_eq_empty_of_gt_maxWordLen {M : PartialDFA Q α} {L : Language α}
    (hM : M.IsMinimalPartialDFA L) (hfin : L.Finite) {i : ℕ} (hi : maxWordLen L < i) :
    posLayer M i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro q hq
  obtain ⟨u, hulen, hu⟩ := (mem_posLayer_iff M i q).mp hq
  obtain ⟨z, hz⟩ := (M.isTrim_iff.mp (M.isMinimalPartialDFA_iff L |>.mp hM).2.1).2 q
  have huz : u ++ z ∈ L := by
    rw [← (M.isMinimalPartialDFA_iff L |>.mp hM).1, ← M.mem_acceptsFrom_of_eval hu]
    exact hz
  have hle := le_maxWordLen_of_mem hfin huz
  rw [List.length_append, hulen] at hle
  omega

/-- Positional layer sizes are invariant under partial DFA isomorphism. -/
theorem card_posLayer_iso {M : PartialDFA Q α} {M' : PartialDFA Q' α}
    (e : PartialDFA.Iso M M') (i : ℕ) :
    (posLayer M' i).card = (posLayer M i).card := by
  refine Finset.card_bij (fun q' _ ↦ e.toEquiv.symm q') ?_ ?_ ?_
  · intro q' hq'
    obtain ⟨w, hlen, hev⟩ := (mem_posLayer_iff M' i q').mp hq'
    rw [e.map_eval] at hev
    cases h : M.eval w with
    | none => simp [h] at hev
    | some q =>
      simp only [h, Option.map_some, Option.some.injEq] at hev
      subst hev
      rw [Equiv.symm_apply_apply]
      exact (mem_posLayer_iff M i q).mpr ⟨w, hlen, h⟩
  · intro q₁' _ q₂' _ h
    exact e.toEquiv.symm.injective h
  · intro q hq
    obtain ⟨w, hlen, hev⟩ := (mem_posLayer_iff M i q).mp hq
    refine ⟨e.toEquiv q, (mem_posLayer_iff M' i (e.toEquiv q)).mpr ?_, e.toEquiv.symm_apply_apply q⟩
    exact ⟨w, hlen, by rw [e.map_eval, hev]; rfl⟩

/-- Position-unfolding upper bound $U(M, D) = \max_{1 \le i \le D}(h_{i-1} + h_i - 1)$
(`main.tex:558`). -/
noncomputable def posUpperBound (M : PartialDFA Q α) (D : ℕ) : ℕ :=
  (Finset.Icc 1 D).sup (fun i ↦ (posLayer M (i - 1)).card + (posLayer M i).card - 1)

theorem le_posUpperBound (M : PartialDFA Q α) {D i : ℕ} (hi1 : 1 ≤ i) (hiD : i ≤ D) :
    (posLayer M (i - 1)).card + (posLayer M i).card - 1 ≤ posUpperBound M D :=
  Finset.le_sup (f := fun j ↦ (posLayer M (j - 1)).card + (posLayer M j).card - 1)
    (Finset.mem_Icc.mpr ⟨hi1, hiD⟩)

theorem posUpperBound_le_iff (M : PartialDFA Q α) {D b : ℕ} :
    posUpperBound M D ≤ b ↔
      ∀ i, 1 ≤ i → i ≤ D → (posLayer M (i - 1)).card + (posLayer M i).card - 1 ≤ b := by
  unfold posUpperBound
  rw [Finset.sup_le_iff]
  simp only [Finset.mem_Icc, and_imp]

theorem posUpperBound_iso {M : PartialDFA Q α} {M' : PartialDFA Q' α}
    (e : PartialDFA.Iso M M') (D : ℕ) :
    posUpperBound M' D = posUpperBound M D := by
  unfold posUpperBound
  congr 1
  funext i
  rw [card_posLayer_iso e (i - 1), card_posLayer_iso e i]

/-- State space $V = \bigcup_{0 \le i \le D} V_i$ of the position-unfolding partial DFA
(`main.tex:581-595`). -/
abbrev UnfoldState (M : PartialDFA Q α) (D : ℕ) : Type _ :=
  (i : Fin (D + 1)) × {q : Q // q ∈ posLayer M i.val}

private lemma unfoldState_ext {M : PartialDFA Q α} {D : ℕ}
    {i₁ i₂ : Fin (D + 1)} {q₁ q₂ : Q} {h₁ : q₁ ∈ posLayer M i₁.val} {h₂ : q₂ ∈ posLayer M i₂.val}
    (hi : i₁ = i₂) (hq : q₁ = q₂) :
    (⟨i₁, ⟨q₁, h₁⟩⟩ : UnfoldState M D) = ⟨i₂, ⟨q₂, h₂⟩⟩ := by
  subst hi
  subst hq
  rfl

/-- Layer-wise position-unfolding partial DFA $M'$ (`main.tex:592-612`). -/
noncomputable def positionUnfolding (M : PartialDFA Q α) (D : ℕ) :
    PartialDFA (UnfoldState M D) α where
  start := ⟨⟨0, Nat.zero_lt_succ D⟩,
    ⟨M.start, by rw [posLayer_zero]; exact Finset.mem_singleton_self _⟩⟩
  accept := {v | v.2.val ∈ M.accept}
  step v a :=
    if hlt : v.1.val < D then
      match hstep : M.step v.2.val a with
      | none => none
      | some q =>
        some ⟨⟨v.1.val + 1, by omega⟩, ⟨q, by
          obtain ⟨w, hlen, hev⟩ := (mem_posLayer_iff M v.1.val v.2.val).mp v.2.property
          refine (mem_posLayer_iff M (v.1.val + 1) q).mpr ⟨w ++ [a], by simp [hlen], ?_⟩
          rw [PartialDFA.eval_append, hev, Option.bind_some, PartialDFA.evalFrom_singleton]
          exact hstep⟩⟩
    else none

private lemma positionUnfolding_evalFrom_eq {M : PartialDFA Q α} {D : ℕ}
    (v : UnfoldState M D) (w : List α) (hbound : v.1.val + w.length ≤ D) :
    ∀ (q : Q), M.evalFrom v.2.val w = some q →
      ∃ (hq : q ∈ posLayer M (v.1.val + w.length)),
        (positionUnfolding M D).evalFrom v w =
          some ⟨⟨v.1.val + w.length, by omega⟩, ⟨q, hq⟩⟩ := by
  induction w generalizing v with
  | nil =>
    intro q hq
    simp only [PartialDFA.evalFrom_nil, Option.some.injEq] at hq
    subst q
    exact ⟨v.2.property, rfl⟩
  | cons a w ih =>
    intro q hq
    rw [PartialDFA.evalFrom_cons] at hq
    cases hs : M.step v.2.val a with
    | none => simp [hs] at hq
    | some p =>
      simp only [hs, Option.bind_some] at hq
      have hv_lt : v.1.val < D := by simp only [List.length_cons] at hbound; omega
      have hp_layer : p ∈ posLayer M (v.1.val + 1) := by
        obtain ⟨u, hulen, hu⟩ := (mem_posLayer_iff M v.1.val v.2.val).mp v.2.property
        refine (mem_posLayer_iff M (v.1.val + 1) p).mpr ⟨u ++ [a], by simp [hulen], ?_⟩
        rw [PartialDFA.eval_append, hu, Option.bind_some, PartialDFA.evalFrom_singleton]
        exact hs
      let v' : UnfoldState M D := ⟨⟨v.1.val + 1, by omega⟩, ⟨p, hp_layer⟩⟩
      have hstep' : (positionUnfolding M D).step v a = some v' := by
        simp only [positionUnfolding, hv_lt, ↓reduceDIte]
        split
        · rename_i hnone; rw [hs] at hnone; cases hnone
        · rename_i q' hq'; rw [hs, Option.some.injEq] at hq'; subst q'; rfl
      have hbound' : v'.1.val + w.length ≤ D := by
        simp only [v', List.length_cons] at hbound ⊢
        omega
      obtain ⟨hq_layer, hev'⟩ := ih v' hbound' q hq
      have hlen_eq : v'.1.val + w.length = v.1.val + (a :: w).length := by
        simp only [v', List.length_cons]; omega
      have hq_layer' : q ∈ posLayer M (v.1.val + (a :: w).length) := hlen_eq ▸ hq_layer
      refine ⟨hq_layer', ?_⟩
      rw [PartialDFA.evalFrom_cons, hstep', Option.bind_some, hev']
      exact congrArg some (unfoldState_ext (Fin.ext hlen_eq) rfl)

private lemma positionUnfolding_evalFrom_proj {M : PartialDFA Q α} {D : ℕ}
    (v v' : UnfoldState M D) (w : List α)
    (hev : (positionUnfolding M D).evalFrom v w = some v') :
    M.evalFrom v.2.val w = some v'.2.val := by
  induction w generalizing v with
  | nil =>
    simp only [PartialDFA.evalFrom_nil, Option.some.injEq] at hev
    subst v'
    rfl
  | cons a w ih =>
    rw [PartialDFA.evalFrom_cons] at hev ⊢
    cases hs' : (positionUnfolding M D).step v a with
    | none => simp [hs'] at hev
    | some u =>
      simp only [hs', Option.bind_some] at hev
      dsimp only [positionUnfolding] at hs'
      split_ifs at hs' with hlt
      · split at hs'
        · cases hs'
        · rename_i p hp
          simp only [Option.some.injEq] at hs'
          subst u
          rw [hp, Option.bind_some]
          exact ih _ hev

/-- `positionUnfolding M (maxWordLen L)` accepts the exact same language `L`
(`main.tex:614-616`). -/
theorem positionUnfolding_accepts {M : PartialDFA Q α} {L : Language α}
    (hML : M.accepts = L) (hfin : L.Finite) :
    (positionUnfolding M (maxWordLen L)).accepts = L := by
  ext w
  rw [PartialDFA.mem_accepts]
  constructor
  · rintro ⟨v', hv'_acc, hv'_eval⟩
    rw [← hML, PartialDFA.mem_accepts]
    exact ⟨v'.2.val, hv'_acc, positionUnfolding_evalFrom_proj _ v' w hv'_eval⟩
  · intro hwL
    have hwM : w ∈ M.accepts := hML.symm ▸ hwL
    obtain ⟨q, hq_acc, hq_eval⟩ := (M.mem_accepts w).mp hwM
    have hbound : (positionUnfolding M (maxWordLen L)).start.1.val + w.length ≤ maxWordLen L := by
      simpa [positionUnfolding] using le_maxWordLen_of_mem hfin hwL
    obtain ⟨hq_layer, hev⟩ := positionUnfolding_evalFrom_eq _ w hbound q hq_eval
    exact ⟨⟨⟨0 + w.length, by omega⟩, ⟨q, hq_layer⟩⟩, hq_acc, hev⟩

/-- Offset function for flattening `(i : Fin m) × Fin (f i)`. -/
private def sigmaOffset {m : ℕ} (f : Fin m → ℕ) (i : Fin m) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), f j

private lemma sigmaOffset_add_lt {m : ℕ} (f : Fin m → ℕ) (p : (i : Fin m) × Fin (f i)) :
    sigmaOffset f p.1 + p.2.val < ∑ j : Fin m, f j := by
  rcases p with ⟨i, r⟩
  have hle : ∑ j ∈ Finset.univ.filter (· ≤ i), f j ≤ ∑ j : Fin m, f j :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
  have hfilt : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
    ext j
    simp [le_iff_eq_or_lt, eq_comm]
  have hnotmem : i ∉ Finset.univ.filter (· < i) := by simp
  rw [hfilt, Finset.sum_insert hnotmem, Nat.add_comm] at hle
  have hr : r.val < f i := r.isLt
  change sigmaOffset f i + r.val < ∑ j : Fin m, f j
  unfold sigmaOffset
  omega

/-- Forward map flattening `(i : Fin m) × Fin (f i)` into `Fin (∑ i, f i)`. -/
private def sigmaFinToFun {m : ℕ} (f : Fin m → ℕ) (p : (i : Fin m) × Fin (f i)) :
    Fin (∑ j : Fin m, f j) :=
  ⟨sigmaOffset f p.1 + p.2.val, sigmaOffset_add_lt f p⟩

/-- Flatten `(i : Fin m) × Fin (f i)` into `Fin (∑ i, f i)` preserving the layer order `i`. -/
private noncomputable def sigmaFinEquiv {m : ℕ} (f : Fin m → ℕ) :
    ((i : Fin m) × Fin (f i)) ≃ Fin (∑ i : Fin m, f i) := by
  have hoffset_lt : ∀ {i j : Fin m}, i < j → sigmaOffset f i + f i ≤ sigmaOffset f j := by
    intro i j hij
    have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ.filter (· < j) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with rfl | hxi
      · exact hij
      · exact lt_trans hxi hij
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsub (fun _ _ _ ↦ Nat.zero_le _)
    have hnotmem : i ∉ Finset.univ.filter (· < i) := by simp
    rw [Finset.sum_insert hnotmem, Nat.add_comm] at hle
    exact hle
  have hinj : Function.Injective (sigmaFinToFun f) := by
    rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ heq
    have hval : sigmaOffset f i₁ + r₁.val = sigmaOffset f i₂ + r₂.val := by
      simpa [sigmaFinToFun] using congrArg Fin.val heq
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have := hoffset_lt hlt; have := r₁.isLt; omega
    · have hr_eq : r₁.val = r₂.val := by omega
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hr_eq))
    · have := hoffset_lt hgt; have := r₂.isLt; omega
  have hcard : Fintype.card ((i : Fin m) × Fin (f i)) = Fintype.card (Fin (∑ i : Fin m, f i)) := by
    simp
  exact Equiv.ofBijective (sigmaFinToFun f)
    ((Fintype.bijective_iff_injective_and_card (sigmaFinToFun f)).mpr ⟨hinj, hcard⟩)

private lemma sigmaFinEquiv_val {m : ℕ} (f : Fin m → ℕ) (p : (i : Fin m) × Fin (f i)) :
    (sigmaFinEquiv f p : ℕ) = sigmaOffset f p.1 + p.2.val := by
  unfold sigmaFinEquiv
  rw [Equiv.ofBijective_apply]
  rfl

/-- The position-unfolding DFA `positionUnfolding M D` has bandwidth at most `posUpperBound M D`
when `D ≥ 1` and every layer `0 ≤ i ≤ D` is nonempty (`main.tex:633-648`). -/
theorem positionUnfolding_hasBandwidth {M : PartialDFA Q α} {D : ℕ} (hD : 1 ≤ D)
    (hnonempty : ∀ i ≤ D, (posLayer M i).Nonempty) :
    (positionUnfolding M D).HasBandwidth (posUpperBound M D) := by
  classical
  have hU_pos : 0 < posUpperBound M D := by
    have h0 : 0 < (posLayer M 0).card := (hnonempty 0 (Nat.zero_le D)).card_pos
    have h1 : 0 < (posLayer M 1).card := (hnonempty 1 hD).card_pos
    have hle := le_posUpperBound M (i := 1) le_rfl hD
    simp only [Nat.sub_self] at hle
    omega
  let f : Fin (D + 1) → ℕ := fun i ↦ (posLayer M i.val).card
  let layerEquiv : ∀ i : Fin (D + 1), {q : Q // q ∈ posLayer M i.val} ≃ Fin (f i) :=
    fun i ↦ Fintype.equivFinOfCardEq (by simp [f])
  let step1 : UnfoldState M D ≃ ((i : Fin (D + 1)) × Fin (f i)) :=
    Equiv.sigmaCongrRight layerEquiv
  let idx : UnfoldState M D ≃ Fin (∑ i : Fin (D + 1), f i) :=
    step1.trans (sigmaFinEquiv f)
  refine (PartialDFA.hasBandwidth_iff _ _).mpr ⟨hU_pos, ∑ i : Fin (D + 1), f i, idx, ?_⟩
  intro v₁ a v₂ hstep
  dsimp only [positionUnfolding] at hstep
  split_ifs at hstep with hlt
  · split at hstep
    · cases hstep
    · rename_i q hq
      simp only [Option.some.injEq] at hstep
      subst v₂
      set i₁ : Fin (D + 1) := v₁.1
      set i₂ : Fin (D + 1) := ⟨v₁.1.val + 1, by omega⟩
      have hfilt : Finset.univ.filter (· < i₂) = insert i₁ (Finset.univ.filter (· < i₁)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.lt_def, Fin.ext_iff, i₂, i₁]
        omega
      have hnotmem : i₁ ∉ Finset.univ.filter (· < i₁) := by simp
      have hsum_step : sigmaOffset f i₂ = sigmaOffset f i₁ + f i₁ := by
        unfold sigmaOffset
        rw [hfilt, Finset.sum_insert hnotmem, Nat.add_comm]
      have hq_mem : q ∈ posLayer M i₂.val := by
        obtain ⟨w, hlen, hev⟩ := (mem_posLayer_iff M v₁.1.val v₁.2.val).mp v₁.2.property
        refine (mem_posLayer_iff M i₂.val q).mpr ⟨w ++ [a], by simp [i₂, hlen], ?_⟩
        rw [PartialDFA.eval_append, hev, Option.bind_some, PartialDFA.evalFrom_singleton]
        exact hq
      let v₂' : UnfoldState M D := ⟨i₂, ⟨q, hq_mem⟩⟩
      have hx : (idx v₁ : ℕ) = sigmaOffset f i₁ + (layerEquiv i₁ v₁.2).val := by
        simp [idx, step1, sigmaFinEquiv_val, i₁]
      have hy : (idx v₂' : ℕ) = sigmaOffset f i₂ + (layerEquiv i₂ ⟨q, hq_mem⟩).val := by
        simp [idx, step1, sigmaFinEquiv_val, v₂']
      have hr₁ : (layerEquiv i₁ v₁.2).val < f i₁ := (layerEquiv i₁ v₁.2).isLt
      have hr₂ : (layerEquiv i₂ ⟨q, hq_mem⟩).val < f i₂ := (layerEquiv i₂ ⟨q, hq_mem⟩).isLt
      have hle_xy : (idx v₁ : ℕ) ≤ (idx v₂' : ℕ) := by omega
      have hdist_eq : circularDist (∑ i : Fin (D + 1), f i) (idx v₁) (idx v₂') =
          (idx v₂' : ℕ) - (idx v₁ : ℕ) :=
        circularDist_eq_sub hle_xy (idx v₂').isLt
      change 0 < circularDist (∑ i : Fin (D + 1), f i) (idx v₁) (idx v₂') ∧
        circularDist (∑ i : Fin (D + 1), f i) (idx v₁) (idx v₂') ≤ posUpperBound M D
      rw [hdist_eq]
      have hleU : f i₁ + f i₂ - 1 ≤ posUpperBound M D := by
        have hsub : i₂.val - 1 = i₁.val := by simp [i₂, i₁]
        have := le_posUpperBound M (D := D) (i := i₂.val) (by simp [i₂]) (by simp [i₂]; omega)
        simpa [f, hsub] using this
      omega

/-- Theorem `thm:posupperbound` (Position-unfolding upper bound, `main.tex:549-567`):
For every finite language $L$ containing at least one nonempty word and any minimal partial DFA
$M$ recognizing $L$, $L$ is recognized by a $U(L)$-BW-DFA and
$\mathrm{bw}_{\mathrm{DFA}}(L) \le U(L)$. -/
theorem dfaBandwidth_le_posUpperBound {M : PartialDFA Q α} {L : Language α}
    (hM : M.IsMinimalPartialDFA L) (hfin : L.Finite) (hne_word : ∃ w ∈ L, w ≠ []) :
    dfaBandwidth L ≤ posUpperBound M (maxWordLen L) := by
  have hML : M.accepts = L := (M.isMinimalPartialDFA_iff L).mp hM |>.1
  have hne : L.Nonempty := let ⟨w, hw, _⟩ := hne_word; ⟨w, hw⟩
  have hD : 1 ≤ maxWordLen L := maxWordLen_pos_of_exists_nonempty hfin hne_word
  have hbw : (positionUnfolding M (maxWordLen L)).HasBandwidth (posUpperBound M (maxWordLen L)) :=
    positionUnfolding_hasBandwidth hD
      (fun i hi ↦ posLayer_nonempty_of_le_maxWordLen hML hfin hne hi)
  have his : IsBandwidthDFALanguage (posUpperBound M (maxWordLen L)) L := by
    have hacc := positionUnfolding_accepts hML hfin
    have := IsBandwidthDFALanguage.of_partialDFA hbw
    rwa [hacc] at this
  exact dfaBandwidth_le_of_isBandwidth his

/-- Every finite language over an arbitrary alphabet admits a $k$-BW-DFA for some $k \ge 1$. -/
theorem exists_isBandwidthDFALanguage_of_finite {α : Type*} {L : Language α} (hfin : L.Finite) :
    ∃ k : ℕ, IsBandwidthDFALanguage k L := by
  by_cases hne_word : ∃ w ∈ L, w ≠ []
  · have hne : L.Nonempty := let ⟨w, hw, _⟩ := hne_word; ⟨w, hw⟩
    have : Finite (NonemptyResidual L) := nonemptyResidual_finite hfin
    let _ : Fintype (NonemptyResidual L) := Fintype.ofFinite _
    let M := minimalPartialDFA L hne
    have hM := minimalPartialDFA_isMinimal L hne
    have hML : M.accepts = L := (M.isMinimalPartialDFA_iff L).mp hM |>.1
    have hD : 1 ≤ maxWordLen L := maxWordLen_pos_of_exists_nonempty hfin hne_word
    have hbw := positionUnfolding_hasBandwidth (M := M) hD
      (fun i hi ↦ posLayer_nonempty_of_le_maxWordLen hML hfin hne hi)
    refine ⟨posUpperBound M (maxWordLen L), ?_⟩
    have hacc := positionUnfolding_accepts hML hfin
    have := IsBandwidthDFALanguage.of_partialDFA hbw
    rwa [hacc] at this
  · push Not at hne_word
    by_cases hnil : [] ∈ L
    · have hL : L = (1 : Language α) := by
        ext w
        rw [Language.mem_one]
        exact ⟨fun hw ↦ hne_word w hw, fun h ↦ h ▸ hnil⟩
      exact ⟨1, hL ▸ isBandwidthDFALanguage_one_one α⟩
    · have hL : L = (0 : Language α) := by
        ext w
        simp only [Language.notMem_zero, iff_false]
        intro hw
        exact hnil (hne_word w hw ▸ hw)
      exact ⟨1, hL ▸ isBandwidthDFALanguage_one_zero α⟩

end UpperBound

/-! ## Residual Balls and Residual-Ball Lower Bound -/

section LowerBound

variable {Q Q' α : Type*} [Fintype Q] [Fintype Q']

/-- Ball $B_\ell(p) = \{r \in Q \mid \exists x \in \Sigma^*,\, |x| \le \ell,\,
\hat\delta(p, x) = r\}$ of radius $\ell$ around state $p$ (`main.tex:743-751`). -/
noncomputable def residualBall (M : PartialDFA Q α) (p : Q) (ℓ : ℕ) : Finset Q := by
  classical
  exact Finset.univ.filter (fun r ↦ ∃ x : List α, x.length ≤ ℓ ∧ M.evalFrom p x = some r)

theorem mem_residualBall_iff (M : PartialDFA Q α) (p : Q) (ℓ : ℕ) (r : Q) :
    r ∈ residualBall M p ℓ ↔ ∃ x : List α, x.length ≤ ℓ ∧ M.evalFrom p x = some r := by
  classical
  simp [residualBall]

theorem self_mem_residualBall (M : PartialDFA Q α) (p : Q) (ℓ : ℕ) :
    p ∈ residualBall M p ℓ :=
  (mem_residualBall_iff M p ℓ p).mpr ⟨[], Nat.zero_le ℓ, rfl⟩

theorem card_residualBall_pos (M : PartialDFA Q α) (p : Q) (ℓ : ℕ) :
    1 ≤ (residualBall M p ℓ).card :=
  Finset.one_le_card.mpr ⟨p, self_mem_residualBall M p ℓ⟩

/-- Every positional layer $H_i$ is contained in the ball $B_i(q_0)$ (`main.tex:830`). -/
theorem posLayer_subset_residualBall (M : PartialDFA Q α) (i : ℕ) :
    posLayer M i ⊆ residualBall M M.start i := by
  intro q hq
  obtain ⟨w, hlen, hev⟩ := (mem_posLayer_iff M i q).mp hq
  exact (mem_residualBall_iff M M.start i q).mpr ⟨w, hlen.le, hev⟩

/-- Shortest-path loop removal: if `r` is reachable from `p` in `M`, then `r` is reachable by a
word of length at most `Fintype.card Q - 1` (`main.tex:863`). -/
private theorem exists_short_word_evalFrom (M : PartialDFA Q α) {p r : Q} {x : List α}
    (hx : M.evalFrom p x = some r) :
    ∃ y : List α, y.length ≤ Fintype.card Q - 1 ∧ M.evalFrom p y = some r := by
  classical
  have hex : ∃ n : ℕ, ∃ y : List α, y.length = n ∧ M.evalFrom p y = some r :=
    ⟨x.length, x, rfl, hx⟩
  let m := Nat.find hex
  obtain ⟨y, hylen, hy⟩ := Nat.find_spec hex
  refine ⟨y, ?_, hy⟩
  by_contra hgt
  push Not at hgt
  have hcard_pos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨p⟩
  have hge : Fintype.card Q ≤ y.length := by omega
  have hpref : ∀ i : Fin (y.length + 1), ∃ q, M.evalFrom p (y.take i) = some q := by
    intro i
    have hsplit : y.take i ++ y.drop i = y := List.take_append_drop i y
    have hy' : M.evalFrom p (y.take i ++ y.drop i) = some r := hsplit.symm ▸ hy
    obtain ⟨q, hq, -⟩ := (M.evalFrom_append_eq_some_iff p r (y.take i) (y.drop i)).mp hy'
    exact ⟨q, hq⟩
  let f : Fin (y.length + 1) → Q := fun i ↦ (hpref i).choose
  have hf : ∀ i : Fin (y.length + 1), M.evalFrom p (y.take i) = some (f i) :=
    fun i ↦ (hpref i).choose_spec
  have hlt_card : Fintype.card Q < Fintype.card (Fin (y.length + 1)) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt_card
  wlog hile : (i : ℕ) < (j : ℕ) generalizing i j
  · exact this j i hij.symm hfeq.symm (by omega)
  let y' := y.take i ++ y.drop j
  have hy'_len : y'.length < m := by
    simp only [y', List.length_append, List.length_take, List.length_drop]
    omega
  have hy'_eval : M.evalFrom p y' = some r := by
    have hsplit_j : y.take j ++ y.drop j = y := List.take_append_drop j y
    have hy_j : M.evalFrom p (y.take j ++ y.drop j) = some r := hsplit_j.symm ▸ hy
    rw [PartialDFA.evalFrom_append, hf j, Option.bind_some] at hy_j
    rw [PartialDFA.evalFrom_append, hf i, Option.bind_some, hfeq]
    exact hy_j
  exact Nat.find_min hex hy'_len ⟨y', rfl, hy'_eval⟩

/-- For all $\ell \ge |Q| - 1$, $B_\ell(p) = B_{|Q| - 1}(p)$ (`main.tex:863`). -/
theorem residualBall_eq_of_ge_card_sub_one (M : PartialDFA Q α) (p : Q) {ℓ : ℕ}
    (hℓ : Fintype.card Q - 1 ≤ ℓ) :
    residualBall M p ℓ = residualBall M p (Fintype.card Q - 1) := by
  ext r
  rw [mem_residualBall_iff, mem_residualBall_iff]
  constructor
  · rintro ⟨x, -, hx⟩
    exact exists_short_word_evalFrom M hx
  · rintro ⟨y, hylen, hy⟩
    exact ⟨y, hylen.trans hℓ, hy⟩

/-- Residual ball sizes are invariant under partial DFA isomorphism. -/
theorem card_residualBall_iso {M : PartialDFA Q α} {M' : PartialDFA Q' α}
    (e : PartialDFA.Iso M M') (p : Q) (ℓ : ℕ) :
    (residualBall M' (e.toEquiv p) ℓ).card = (residualBall M p ℓ).card := by
  refine Finset.card_bij (fun r' _ ↦ e.toEquiv.symm r') ?_ ?_ ?_
  · intro r' hr'
    obtain ⟨x, hlen, hev⟩ := (mem_residualBall_iff M' (e.toEquiv p) ℓ r').mp hr'
    rw [e.map_evalFrom] at hev
    cases h : M.evalFrom p x with
    | none => simp [h] at hev
    | some r =>
      simp only [h, Option.map_some, Option.some.injEq] at hev
      subst hev
      rw [Equiv.symm_apply_apply]
      exact (mem_residualBall_iff M p ℓ r).mpr ⟨x, hlen, h⟩
  · intro r₁' _ r₂' _ h
    exact e.toEquiv.symm.injective h
  · intro r hr
    obtain ⟨x, hlen, hev⟩ := (mem_residualBall_iff M p ℓ r).mp hr
    refine ⟨e.toEquiv r, (mem_residualBall_iff M' (e.toEquiv p) ℓ (e.toEquiv r)).mpr ?_,
      e.toEquiv.symm_apply_apply r⟩
    exact ⟨x, hlen, by rw [e.map_evalFrom, hev]; rfl⟩

/-- Ceiling quotient $\lceil a / \ell \rceil \le k \iff a \le \ell k$ for $\ell \ge 1$. -/
theorem natCeil_div_le_iff {a ℓ k : ℕ} (hℓ : 1 ≤ ℓ) :
    ⌈(a : ℚ) / (ℓ : ℚ)⌉₊ ≤ k ↔ a ≤ ℓ * k := by
  have hℓ_pos : (0 : ℚ) < (ℓ : ℚ) := by exact_mod_cast (show 0 < ℓ by omega)
  rw [Nat.ceil_le, div_le_iff₀ hℓ_pos]
  norm_cast
  rw [Nat.mul_comm]

/-- Residual-ball lower bound
$\mathrm{LB}_{\mathrm{ball}}(M) = \max_{p \in Q,\, \ell \ge 1} \lceil(|B_\ell(p)| - 1)/\ell\rceil$,
computed over $1 \le \ell \le |Q| - 1$ (`main.tex:788-795, 863`). -/
noncomputable def residualBallLowerBound (M : PartialDFA Q α) : ℕ :=
  Finset.univ.sup fun p : Q ↦
    (Finset.Icc 1 (Fintype.card Q - 1)).sup fun ℓ ↦
      ⌈(((residualBall M p ℓ).card - 1 : ℕ) : ℚ) / (ℓ : ℚ)⌉₊

/-- For EVERY state `p` and EVERY radius `ℓ ≥ 1` (unbounded), the ceiling ratio is bounded by
`residualBallLowerBound M` (`main.tex:788-795, 863`). -/
theorem ceil_residualBall_le_lowerBound (M : PartialDFA Q α) (p : Q) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ⌈(((residualBall M p ℓ).card - 1 : ℕ) : ℚ) / (ℓ : ℚ)⌉₊ ≤ residualBallLowerBound M := by
  by_cases hcard : Fintype.card Q ≤ 1
  · have hball_le : (residualBall M p ℓ).card ≤ 1 :=
      (Finset.card_le_univ _).trans hcard
    have hsub0 : (residualBall M p ℓ).card - 1 = 0 := by omega
    simp [hsub0]
  · by_cases hle : ℓ ≤ Fintype.card Q - 1
    · refine le_trans ?_ (Finset.le_sup (f := fun q : Q ↦
        (Finset.Icc 1 (Fintype.card Q - 1)).sup fun m ↦
          ⌈(((residualBall M q m).card - 1 : ℕ) : ℚ) / (m : ℚ)⌉₊) (Finset.mem_univ p))
      exact Finset.le_sup (f := fun m ↦ ⌈(((residualBall M p m).card - 1 : ℕ) : ℚ) / (m : ℚ)⌉₊)
        (Finset.mem_Icc.mpr ⟨hℓ, hle⟩)
    · have hge : Fintype.card Q - 1 ≤ ℓ := by omega
      have hcard_pos : 1 ≤ Fintype.card Q - 1 := by omega
      rw [residualBall_eq_of_ge_card_sub_one M p hge]
      have hmono : ⌈(((residualBall M p (Fintype.card Q - 1)).card - 1 : ℕ) : ℚ) / (ℓ : ℚ)⌉₊ ≤
          ⌈(((residualBall M p (Fintype.card Q - 1)).card - 1 : ℕ) : ℚ) /
            ((Fintype.card Q - 1 : ℕ) : ℚ)⌉₊ := by
        apply Nat.ceil_mono
        have hnum : (0 : ℚ) ≤ (((residualBall M p (Fintype.card Q - 1)).card - 1 : ℕ) : ℚ) := by
          positivity
        have hpos : (0 : ℚ) < ((Fintype.card Q - 1 : ℕ) : ℚ) := by
          exact_mod_cast (show 0 < Fintype.card Q - 1 by omega)
        have hle_q : ((Fintype.card Q - 1 : ℕ) : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hge
        exact div_le_div_of_nonneg_left hnum hpos hle_q
      refine hmono.trans ?_
      refine le_trans ?_ (Finset.le_sup (f := fun q : Q ↦
        (Finset.Icc 1 (Fintype.card Q - 1)).sup fun m ↦
          ⌈(((residualBall M q m).card - 1 : ℕ) : ℚ) / (m : ℚ)⌉₊) (Finset.mem_univ p))
      exact Finset.le_sup (f := fun m ↦ ⌈(((residualBall M p m).card - 1 : ℕ) : ℚ) / (m : ℚ)⌉₊)
        (Finset.mem_Icc.mpr ⟨hcard_pos, le_rfl⟩)

/-- Upper-bound characterization of `residualBallLowerBound M`. -/
theorem residualBallLowerBound_le_iff (M : PartialDFA Q α) {k : ℕ} :
    residualBallLowerBound M ≤ k ↔
      ∀ p : Q, ∀ ℓ, 1 ≤ ℓ →
        ⌈(((residualBall M p ℓ).card - 1 : ℕ) : ℚ) / (ℓ : ℚ)⌉₊ ≤ k := by
  constructor
  · intro hk p ℓ hℓ
    exact (ceil_residualBall_le_lowerBound M p hℓ).trans hk
  · intro hall
    unfold residualBallLowerBound
    rw [Finset.sup_le_iff]
    intro p _
    rw [Finset.sup_le_iff]
    intro ℓ hℓ
    exact hall p ℓ (Finset.mem_Icc.mp hℓ).1

/-- `residualBallLowerBound` is invariant under partial DFA isomorphism. -/
theorem residualBallLowerBound_iso {M : PartialDFA Q α} {M' : PartialDFA Q' α}
    (e : PartialDFA.Iso M M') :
    residualBallLowerBound M' = residualBallLowerBound M := by
  refine le_antisymm ?_ ?_
  · rw [residualBallLowerBound_le_iff]
    intro p' ℓ hℓ
    have hcard : (residualBall M' p' ℓ).card = (residualBall M (e.toEquiv.symm p') ℓ).card := by
      have h := card_residualBall_iso e (e.toEquiv.symm p') ℓ
      simpa using h
    rw [hcard]
    exact ceil_residualBall_le_lowerBound M (e.toEquiv.symm p') hℓ
  · rw [residualBallLowerBound_le_iff]
    intro p ℓ hℓ
    rw [← card_residualBall_iso e p ℓ]
    exact ceil_residualBall_le_lowerBound M' (e.toEquiv p) hℓ

/-- When `L` contains a nonempty word, $\mathrm{LB}_{\mathrm{ball}}(M) \ge 1$. -/
theorem residualBallLowerBound_pos {M : PartialDFA Q α} {L : Language α}
    (hM : M.IsMinimalPartialDFA L) (hfin : L.Finite) (hne_word : ∃ w ∈ L, w ≠ []) :
    1 ≤ residualBallLowerBound M := by
  classical
  obtain ⟨w, hwL, hwne⟩ := hne_word
  cases w with
  | nil => exact absurd rfl hwne
  | cons a w =>
    have hML : M.accepts = L := (M.isMinimalPartialDFA_iff L).mp hM |>.1
    have hwM : [a] ++ w ∈ M.accepts := by simpa [hML] using hwL
    obtain ⟨q₁, hq₁⟩ := M.eval_ne_none_of_append_mem hwM
    have hne : q₁ ≠ M.start := by
      intro heq
      subst heq
      exact hM.acyclic hfin (List.cons_ne_nil a []) hq₁
    have hmem0 : M.start ∈ residualBall M M.start 1 := self_mem_residualBall M M.start 1
    have hmem1 : q₁ ∈ residualBall M M.start 1 :=
      (mem_residualBall_iff M M.start 1 q₁).mpr ⟨[a], le_rfl, hq₁⟩
    have hcard2 : 2 ≤ (residualBall M M.start 1).card := by
      have hsub : ({M.start, q₁} : Finset Q) ⊆ residualBall M M.start 1 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc 2 = ({M.start, q₁} : Finset Q).card := (Finset.card_pair hne.symm).symm
        _ ≤ (residualBall M M.start 1).card := Finset.card_le_card hsub
    have hle := ceil_residualBall_le_lowerBound M M.start (ℓ := 1) le_rfl
    have h1 : 1 ≤ ⌈(((residualBall M M.start 1).card - 1 : ℕ) : ℚ) / (1 : ℚ)⌉₊ := by
      simp only [div_one, Nat.ceil_natCast]
      omega
    exact h1.trans hle

/-- Core ball-growth inequality (`main.tex:765-783`): for any $k$-BW-DFA $A$ recognizing $L$,
$|B_\ell(p)| - 1 \le \ell k$ for every state $p$ of the minimal partial DFA $M$ and $\ell \ge 1$. -/
private theorem card_residualBall_sub_one_le {Q_A : Type*} [Finite Q_A]
    {M : PartialDFA Q α} {A : PartialDFA Q_A α} {L : Language α}
    (hM : M.IsMinimalPartialDFA L) (hA_acc : A.accepts = L)
    {k : ℕ} (hA_bw : A.HasBandwidth k) (p : Q) (ℓ : ℕ) :
    (residualBall M p ℓ).card - 1 ≤ ℓ * k := by
  classical
  let _ : Fintype Q_A := Fintype.ofFinite Q_A
  obtain ⟨pA, hpA_res⟩ := hM.exists_same_residual hA_acc p
  obtain ⟨m, idx, hpA0, hstep⟩ := PartialDFA.hasBandwidth_exists_idx_zero hA_bw pA
  have hm_eq : m = Fintype.card Q_A := by
    have := Fintype.card_congr idx
    simpa using this.symm
  have hQ_le : Fintype.card Q ≤ m := by
    rw [hm_eq]
    exact hM.card_le_of_accepts_eq hA_acc
  by_cases hwrap : m ≤ ℓ * k
  · have hball_le : (residualBall M p ℓ).card ≤ Fintype.card Q := Finset.card_le_univ _
    omega
  · push Not at hwrap
    have htransfer : ∀ r ∈ residualBall M p ℓ,
        ∃ rA : Q_A, A.acceptsFrom rA = M.acceptsFrom r ∧ (idx rA : ℕ) ≤ ℓ * k := by
      intro r hr
      obtain ⟨x, hxlen, hxeval⟩ := (mem_residualBall_iff M p ℓ r).mp hr
      obtain ⟨rA, hrA_eval, hrA_res⟩ := hM.evalFrom_transfer hpA_res hxeval
      have hno : x.length * k < m := by
        have := Nat.mul_le_mul_right k hxlen
        omega
      have hidx_le := A.evalFrom_idx_le_of_bandwidth idx hstep hpA0 hno hrA_eval
      exact ⟨rA, hrA_res, hidx_le.trans (Nat.mul_le_mul_right k hxlen)⟩
    let φ : {r : Q // r ∈ residualBall M p ℓ} → Fin (ℓ * k + 1) :=
      fun r ↦ ⟨(idx (htransfer r.1 r.2).choose : ℕ),
        Nat.lt_succ_of_le (htransfer r.1 r.2).choose_spec.2⟩
    have hφ_inj : Function.Injective φ := by
      intro r₁ r₂ heq
      have hval : (φ r₁).val = (φ r₂).val := congrArg Fin.val heq
      have hidx_eq : idx (htransfer r₁.1 r₁.2).choose = idx (htransfer r₂.1 r₂.2).choose :=
        Fin.ext hval
      have hrA_eq : (htransfer r₁.1 r₁.2).choose = (htransfer r₂.1 r₂.2).choose :=
        idx.injective hidx_eq
      have hres_eq : M.acceptsFrom r₁.1 = M.acceptsFrom r₂.1 := by
        rw [← (htransfer r₁.1 r₁.2).choose_spec.1, ← (htransfer r₂.1 r₂.2).choose_spec.1, hrA_eq]
      exact Subtype.ext (((M.isMinimalPartialDFA_iff L).mp hM).2.2 hres_eq)
    have hcard := Fintype.card_le_of_injective φ hφ_inj
    simp only [Fintype.card_coe, Fintype.card_fin] at hcard
    omega

/-- Theorem `lem:residual-ball` (Residual-ball lower bound, `main.tex:753-785`):
For every finite language $L$ and minimal partial DFA $M$ recognizing $L$,
$\mathrm{LB}_{\mathrm{ball}}(L) \le \mathrm{bw}_{\mathrm{DFA}}(L)$. -/
theorem residualBallLowerBound_le_dfaBandwidth {M : PartialDFA Q α} {L : Language α}
    (hM : M.IsMinimalPartialDFA L) (hfin : L.Finite) :
    residualBallLowerBound M ≤ dfaBandwidth L := by
  refine le_dfaBandwidth (exists_isBandwidthDFALanguage_of_finite hfin) ?_
  intro k hk
  obtain ⟨n, A, hAbw, hAacc⟩ := isBandwidthDFALanguage_iff.mp hk
  rw [residualBallLowerBound_le_iff]
  intro p ℓ hℓ
  rw [natCeil_div_le_iff hℓ]
  exact card_residualBall_sub_one_le hM hAacc hAbw p ℓ

/-! ## Gap Between Bounds -/

/-- Gap Theorem (`main.tex:809-861`):
For every finite language $L$ containing at least one nonempty word and minimal partial DFA $M$
recognizing $L$ with $D = \max\{|w| \mid w \in L\}$,
$$\mathrm{LB}_{\mathrm{ball}}(L) \le \mathrm{bw}_{\mathrm{DFA}}(L) \le U(L) \le
1 + (2D - 1)\,\mathrm{LB}_{\mathrm{ball}}(L).$$ -/
theorem bounds_gap_theorem {M : PartialDFA Q α} {L : Language α}
    (hM : M.IsMinimalPartialDFA L) (hfin : L.Finite) (hne_word : ∃ w ∈ L, w ≠ []) :
    residualBallLowerBound M ≤ dfaBandwidth L ∧
    dfaBandwidth L ≤ posUpperBound M (maxWordLen L) ∧
    posUpperBound M (maxWordLen L) ≤ 1 + (2 * maxWordLen L - 1) * residualBallLowerBound M := by
  refine ⟨residualBallLowerBound_le_dfaBandwidth hM hfin,
    dfaBandwidth_le_posUpperBound hM hfin hne_word, ?_⟩
  rw [posUpperBound_le_iff]
  intro i hi1 hiD
  have hlayer_le : ∀ j : ℕ, (posLayer M j).card ≤ 1 + j * residualBallLowerBound M := by
    intro j
    cases j with
    | zero =>
      rw [card_posLayer_zero]
      simp
    | succ j =>
      have hsub := Finset.card_le_card (posLayer_subset_residualBall M (j + 1))
      have hceil := ceil_residualBall_le_lowerBound M M.start (ℓ := j + 1) (by omega)
      rw [natCeil_div_le_iff (by omega)] at hceil
      have hpos := card_residualBall_pos M M.start (j + 1)
      omega
  have h1 := hlayer_le (i - 1)
  have h2 := hlayer_le i
  have hmul : (i - 1) * residualBallLowerBound M + i * residualBallLowerBound M =
      (2 * i - 1) * residualBallLowerBound M := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hmono : (2 * i - 1) * residualBallLowerBound M ≤
      (2 * maxWordLen L - 1) * residualBallLowerBound M :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- $2D$-approximation corollary (`main.tex:863`):
$U(L) \le 2D \cdot \mathrm{LB}_{\mathrm{ball}}(L)$ for every finite language $L$ containing at
least one nonempty word. -/
theorem posUpperBound_le_two_mul_maxWordLen_mul_lowerBound {M : PartialDFA Q α} {L : Language α}
    (hM : M.IsMinimalPartialDFA L) (hfin : L.Finite) (hne_word : ∃ w ∈ L, w ≠ []) :
    posUpperBound M (maxWordLen L) ≤ 2 * maxWordLen L * residualBallLowerBound M := by
  have hgap := (bounds_gap_theorem hM hfin hne_word).2.2
  have hlb := residualBallLowerBound_pos hM hfin hne_word
  have hD := maxWordLen_pos_of_exists_nonempty hfin hne_word
  have hrew : (2 * maxWordLen L - 1) * residualBallLowerBound M + residualBallLowerBound M =
      2 * maxWordLen L * residualBallLowerBound M := by
    have : 2 * maxWordLen L - 1 + 1 = 2 * maxWordLen L := by omega
    calc (2 * maxWordLen L - 1) * residualBallLowerBound M + residualBallLowerBound M
        = (2 * maxWordLen L - 1 + 1) * residualBallLowerBound M := by rw [Nat.add_mul, Nat.one_mul]
      _ = 2 * maxWordLen L * residualBallLowerBound M := by rw [this]
  omega

end LowerBound

/-! ## Example 1: Matching Bounds Family -/

/-- Alphabet $\Sigma_r = \{a_1, \dots, a_r, b_1, \dots, b_r\}$ for Example 1 (`main.tex:870`). -/
abbrev MatchingAlphabet (r : ℕ) : Type := Fin r ⊕ Fin r

/-- Language $L_r = \{a_j b_j \mid 1 \le j \le r\}$ of Example 1 (`ex:1`, `main.tex:874`). -/
def matchingLang (r : ℕ) : Language (MatchingAlphabet r) :=
  {w | ∃ j : Fin r, w = [Sum.inl j, Sum.inr j]}

theorem mem_matchingLang_iff (r : ℕ) (w : List (MatchingAlphabet r)) :
    w ∈ matchingLang r ↔ ∃ j : Fin r, w = [Sum.inl j, Sum.inr j] := by rfl

theorem matchingLang_finite (r : ℕ) : (matchingLang r).Finite := by
  have hsub : ∀ w, w ∈ matchingLang r →
      w ∈ (fun j : Fin r ↦ ([Sum.inl j, Sum.inr j] : List (MatchingAlphabet r))) '' Set.univ := by
    rintro w ⟨j, rfl⟩
    exact ⟨j, Set.mem_univ j, rfl⟩
  exact ((Set.finite_univ (α := Fin r)).image _).subset hsub

theorem maxWordLen_matchingLang {r : ℕ} (hr : 1 ≤ r) :
    maxWordLen (matchingLang r) = 2 := by
  refine maxWordLen_eq_of_bdd ?_ ?_
  · rintro w ⟨j, rfl⟩; simp
  · exact ⟨[Sum.inl ⟨0, hr⟩, Sum.inr ⟨0, hr⟩], ⟨⟨0, hr⟩, rfl⟩, rfl⟩

/-- State space $\{q_0, p_1, \dots, p_r, f\}$ of the minimal partial DFA for $L_r$
(`main.tex:877-885`). -/
inductive MatchingState (r : ℕ) : Type
  /-- Initial state $q_0$. -/
  | init
  /-- Intermediate state $p_j$ reached after reading $a_j$. -/
  | mid (j : Fin r)
  /-- Unique shared accepting state $f$. -/
  | final
  deriving DecidableEq

instance (r : ℕ) : Fintype (MatchingState r) :=
  Fintype.ofEquiv (Option (Option (Fin r)))
    { toFun := fun
        | none => .init
        | some none => .final
        | some (some j) => .mid j
      invFun := fun
        | .init => none
        | .final => some none
        | .mid j => some (some j)
      left_inv := fun x ↦ by rcases x with _ | (_ | _) <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

/-- Minimal partial DFA recognizing $L_r$ (`main.tex:877-885`). -/
def matchingMinDFA (r : ℕ) : PartialDFA (MatchingState r) (MatchingAlphabet r) where
  start := .init
  accept := {.final}
  step q a := match q, a with
    | .init, Sum.inl j => some (.mid j)
    | .mid j, Sum.inr j' => if j = j' then some .final else none
    | _, _ => none

private theorem matchingMinDFA_acceptsFrom_final (r : ℕ) :
    (matchingMinDFA r).acceptsFrom .final = (1 : Language (MatchingAlphabet r)) := by
  ext w
  rw [PartialDFA.mem_acceptsFrom, Language.mem_one]
  cases w with
  | nil => simp [matchingMinDFA]
  | cons a w => simp [matchingMinDFA]

private theorem matchingMinDFA_acceptsFrom_mid (r : ℕ) (j : Fin r) :
    (matchingMinDFA r).acceptsFrom (.mid j) = {[Sum.inr j]} := by
  ext w
  rw [PartialDFA.mem_acceptsFrom]
  cases w with
  | nil => simp [matchingMinDFA]
  | cons a w =>
    cases a with
    | inl i => simp [matchingMinDFA]
    | inr j' =>
      cases w with
      | nil =>
        by_cases hj : j = j'
        · subst hj; simp [matchingMinDFA]
        · simp [matchingMinDFA, hj, Ne.symm hj]
      | cons b w =>
        by_cases hj : j = j' <;> simp [matchingMinDFA, hj]

private theorem matchingMinDFA_accepts (r : ℕ) :
    (matchingMinDFA r).accepts = matchingLang r := by
  ext w
  rw [PartialDFA.mem_accepts, mem_matchingLang_iff]
  cases w with
  | nil => simp [matchingMinDFA]
  | cons a w =>
    cases a with
    | inr j => simp [matchingMinDFA, PartialDFA.eval_cons]
    | inl j =>
      have hstep : (matchingMinDFA r).eval (Sum.inl j :: w) =
          (matchingMinDFA r).evalFrom (.mid j) w := by
        simp [PartialDFA.eval_cons, matchingMinDFA]
      constructor
      · rintro ⟨q, hq_acc, hq_eval⟩
        rw [hstep] at hq_eval
        have hw : w ∈ (matchingMinDFA r).acceptsFrom (.mid j) :=
          (PartialDFA.mem_acceptsFrom _ _ _).mpr ⟨q, hq_acc, hq_eval⟩
        rw [matchingMinDFA_acceptsFrom_mid] at hw
        have hw_eq : w = [Sum.inr j] := hw
        exact ⟨j, by simp [hw_eq]⟩
      · rintro ⟨j', hj'⟩
        simp only [List.cons.injEq, Sum.inl.injEq] at hj'
        rcases hj' with ⟨rfl, rfl⟩
        exact ⟨.final, rfl, by rw [hstep]; simp [matchingMinDFA]⟩

private theorem matchingMinDFA_acceptsFrom_init (r : ℕ) :
    (matchingMinDFA r).acceptsFrom .init = matchingLang r := by
  change (matchingMinDFA r).acceptsFrom (matchingMinDFA r).start = matchingLang r
  rw [← PartialDFA.accepts_eq_acceptsFrom_start]
  exact matchingMinDFA_accepts r

/-- `matchingMinDFA r` is the minimal partial DFA recognizing $L_r$ for $r \ge 1$
(`main.tex:877-888`). -/
theorem matchingMinDFA_isMinimal {r : ℕ} (hr : 1 ≤ r) :
    (matchingMinDFA r).IsMinimalPartialDFA (matchingLang r) := by
  rw [PartialDFA.isMinimalPartialDFA_iff, PartialDFA.isTrim_iff]
  refine ⟨matchingMinDFA_accepts r, ⟨?_, ?_⟩, ?_⟩
  · intro q
    cases q with
    | init => exact ⟨[], rfl⟩
    | mid j => exact ⟨[Sum.inl j], by simp [PartialDFA.eval_cons, matchingMinDFA]⟩
    | final => exact ⟨[Sum.inl ⟨0, hr⟩, Sum.inr ⟨0, hr⟩], by
        simp [PartialDFA.eval_cons, matchingMinDFA]⟩
  · intro q
    cases q with
    | init =>
      rw [matchingMinDFA_acceptsFrom_init]
      exact ⟨[Sum.inl ⟨0, hr⟩, Sum.inr ⟨0, hr⟩], ⟨⟨0, hr⟩, rfl⟩⟩
    | mid j =>
      rw [matchingMinDFA_acceptsFrom_mid]
      exact ⟨[Sum.inr j], rfl⟩
    | final =>
      rw [matchingMinDFA_acceptsFrom_final]
      exact ⟨[], Language.nil_mem_one⟩
  · intro q₁ q₂ heq
    cases q₁ with
    | init =>
      cases q₂ with
      | init => rfl
      | mid j =>
        have hmem : [Sum.inr j] ∈ (matchingMinDFA r).acceptsFrom .init := by
          rw [heq, matchingMinDFA_acceptsFrom_mid]; rfl
        rw [matchingMinDFA_acceptsFrom_init, mem_matchingLang_iff] at hmem
        obtain ⟨i, hi⟩ := hmem
        exact absurd (congrArg List.length hi) (by simp)
      | final =>
        have hmem : [] ∈ (matchingMinDFA r).acceptsFrom .init := by
          rw [heq, matchingMinDFA_acceptsFrom_final]; exact Language.nil_mem_one
        rw [matchingMinDFA_acceptsFrom_init, mem_matchingLang_iff] at hmem
        obtain ⟨i, hi⟩ := hmem
        exact absurd hi (List.cons_ne_nil _ _).symm
    | mid j₁ =>
      cases q₂ with
      | init =>
        have hmem : [Sum.inr j₁] ∈ (matchingMinDFA r).acceptsFrom .init := by
          rw [← heq, matchingMinDFA_acceptsFrom_mid]; rfl
        rw [matchingMinDFA_acceptsFrom_init, mem_matchingLang_iff] at hmem
        obtain ⟨i, hi⟩ := hmem
        exact absurd (congrArg List.length hi) (by simp)
      | mid j₂ =>
        rw [matchingMinDFA_acceptsFrom_mid, matchingMinDFA_acceptsFrom_mid] at heq
        have hmem : [Sum.inr j₁] ∈ ({[Sum.inr j₂]} : Language (MatchingAlphabet r)) := by
          rw [← heq]; rfl
        have hlist : [Sum.inr j₁] = ([Sum.inr j₂] : List (MatchingAlphabet r)) := hmem
        simp only [List.cons.injEq, Sum.inr.injEq, and_true] at hlist
        rw [hlist]
      | final =>
        have hmem : [] ∈ (matchingMinDFA r).acceptsFrom (.mid j₁) := by
          rw [heq, matchingMinDFA_acceptsFrom_final]; exact Language.nil_mem_one
        rw [matchingMinDFA_acceptsFrom_mid] at hmem
        exact absurd hmem (List.cons_ne_nil _ _).symm
    | final =>
      cases q₂ with
      | init =>
        have hmem : [] ∈ (matchingMinDFA r).acceptsFrom .init := by
          rw [← heq, matchingMinDFA_acceptsFrom_final]; exact Language.nil_mem_one
        rw [matchingMinDFA_acceptsFrom_init, mem_matchingLang_iff] at hmem
        obtain ⟨i, hi⟩ := hmem
        exact absurd hi (List.cons_ne_nil _ _).symm
      | mid j =>
        have hmem : [] ∈ (matchingMinDFA r).acceptsFrom (.mid j) := by
          rw [← heq, matchingMinDFA_acceptsFrom_final]; exact Language.nil_mem_one
        rw [matchingMinDFA_acceptsFrom_mid] at hmem
        exact absurd hmem (List.cons_ne_nil _ _).symm
      | final => rfl

/-- Example 1 (`ex:1`, Matching bounds, `main.tex:865-946`):
For every integer $r \ge 1$, the lower bound, exact DFA bandwidth, and upper bound of
$L_r = \{a_j b_j \mid 1 \le j \le r\}$ all coincide and equal $r$:
$$\mathrm{LB}_{\mathrm{ball}}(L_r) = \mathrm{bw}_{\mathrm{DFA}}(L_r) = U(L_r) = r.$$ -/
theorem matchingLang_bounds_eq {r : ℕ} (hr : 1 ≤ r) :
    residualBallLowerBound (matchingMinDFA r) = r ∧
    dfaBandwidth (matchingLang r) = r ∧
    posUpperBound (matchingMinDFA r) (maxWordLen (matchingLang r)) = r := by
  have hM := matchingMinDFA_isMinimal hr
  have hfin := matchingLang_finite r
  have hne_word : ∃ w ∈ matchingLang r, w ≠ [] :=
    ⟨[Sum.inl ⟨0, hr⟩, Sum.inr ⟨0, hr⟩], ⟨⟨0, hr⟩, rfl⟩, List.cons_ne_nil _ _⟩
  have hD : maxWordLen (matchingLang r) = 2 := maxWordLen_matchingLang hr
  -- Step 1: Compute layer sizes h_0 = 1, h_1 = r, h_2 = 1.
  have h0 : (posLayer (matchingMinDFA r) 0).card = 1 := card_posLayer_zero _
  have h1_set : posLayer (matchingMinDFA r) 1 = Finset.univ.image MatchingState.mid := by
    ext q
    rw [mem_posLayer_iff, Finset.mem_image]
    constructor
    · rintro ⟨w, hlen, hev⟩
      cases w with
      | nil => simp at hlen
      | cons a w =>
        have hwlen : w.length = 0 := by simp only [List.length_cons] at hlen; omega
        have hw : w = [] := List.eq_nil_of_length_eq_zero hwlen
        subst hw
        cases a with
        | inl j =>
          simp only [PartialDFA.eval_singleton, matchingMinDFA, Option.some.injEq] at hev
          exact ⟨j, Finset.mem_univ j, hev⟩
        | inr j => simp [PartialDFA.eval_singleton, matchingMinDFA] at hev
    · rintro ⟨j, -, rfl⟩
      exact ⟨[Sum.inl j], rfl, by simp [PartialDFA.eval_singleton, matchingMinDFA]⟩
  have h1 : (posLayer (matchingMinDFA r) 1).card = r := by
    rw [h1_set, Finset.card_image_of_injective _ (fun _ _ h ↦ MatchingState.mid.inj h),
      Finset.card_univ, Fintype.card_fin]
  have h2_set : posLayer (matchingMinDFA r) 2 = {.final} := by
    ext q
    rw [mem_posLayer_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨w, hlen, hev⟩
      cases w with
      | nil => simp at hlen
      | cons a w =>
        cases w with
        | nil => simp at hlen
        | cons b w =>
          have hwlen : w.length = 0 := by simp only [List.length_cons] at hlen; omega
          have hw : w = [] := List.eq_nil_of_length_eq_zero hwlen
          subst hw
          cases a with
          | inr _ => simp [PartialDFA.eval_cons, matchingMinDFA] at hev
          | inl j =>
            cases b with
            | inl _ => simp [PartialDFA.eval_cons, matchingMinDFA] at hev
            | inr j' =>
              by_cases hj : j = j'
              · subst hj; simpa [PartialDFA.eval_cons, matchingMinDFA] using hev.symm
              · simp [PartialDFA.eval_cons, matchingMinDFA, hj] at hev
    · rintro rfl
      exact ⟨[Sum.inl ⟨0, hr⟩, Sum.inr ⟨0, hr⟩], rfl, by
        simp [PartialDFA.eval_cons, matchingMinDFA]⟩
  have h2 : (posLayer (matchingMinDFA r) 2).card = 1 := by
    rw [h2_set, Finset.card_singleton]
  -- Step 2: U(L_r) = max(h_0 + h_1 - 1, h_1 + h_2 - 1) = r.
  have hU : posUpperBound (matchingMinDFA r) (maxWordLen (matchingLang r)) = r := by
    rw [hD]
    refine le_antisymm ?_ ?_
    · rw [posUpperBound_le_iff]
      intro i hi1 hi2
      have hi_cases : i = 1 ∨ i = 2 := by omega
      rcases hi_cases with rfl | rfl
      · simp [h1]
      · simp [h1, h2]
    · have := le_posUpperBound (matchingMinDFA r) (D := 2) (i := 1) le_rfl (by omega)
      simpa [h0, h1] using this
  -- Step 3: LB_ball(L_r) ≥ |B_1(q_0)| - 1 = r.
  have hB1 : residualBall (matchingMinDFA r) .init 1 =
      insert .init (Finset.univ.image MatchingState.mid) := by
    ext q
    rw [mem_residualBall_iff, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨x, hxlen, hev⟩
      cases x with
      | nil =>
        simp only [PartialDFA.evalFrom_nil, Option.some.injEq] at hev
        exact Or.inl hev.symm
      | cons a x =>
        have hxlen0 : x.length = 0 := by simp only [List.length_cons] at hxlen; omega
        have hx : x = [] := List.eq_nil_of_length_eq_zero hxlen0
        subst hx
        cases a with
        | inl j =>
          simp only [PartialDFA.evalFrom_singleton, matchingMinDFA, Option.some.injEq] at hev
          exact Or.inr ⟨j, Finset.mem_univ j, hev⟩
        | inr j => simp [matchingMinDFA] at hev
    · rintro (rfl | ⟨j, -, rfl⟩)
      · exact ⟨[], Nat.zero_le 1, rfl⟩
      · exact ⟨[Sum.inl j], le_rfl, by simp [matchingMinDFA]⟩
  have hB1_card : (residualBall (matchingMinDFA r) .init 1).card = r + 1 := by
    have hnotmem : MatchingState.init ∉ Finset.univ.image (MatchingState.mid (r := r)) := by
      simp
    rw [hB1, Finset.card_insert_of_notMem hnotmem,
      Finset.card_image_of_injective _ (fun _ _ h ↦ MatchingState.mid.inj h),
      Finset.card_univ, Fintype.card_fin]
  have hLB_ge : r ≤ residualBallLowerBound (matchingMinDFA r) := by
    have hceil := ceil_residualBall_le_lowerBound (matchingMinDFA r) .init (ℓ := 1) le_rfl
    simpa [hB1_card] using hceil
  -- Step 4: Chain r ≤ LB_ball(L_r) ≤ bw_DFA(L_r) ≤ U(L_r) = r.
  have hchain := bounds_gap_theorem hM hfin hne_word
  omega

end Papers.arxiv_2608_24246
