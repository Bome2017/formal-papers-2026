module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bisping, Tobias Loch, Mustafa
   Mohsen, Alessio Nicolo Perna, Maximilian Lukas Stamm, "Tempus fugit: Anyone can understand
   temporal logic if they have to save the realm", arXiv:2607.05062,
   https://arxiv.org/abs/2607.05062. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05062.Defs
public import Cslib.Logics.BTL.Basic
import Mathlib.Data.List.FinRange

/-!
# Finite-Trace Semantics, Fragments, AST Evaluator, and `Cslib.Logic.Modal.BTL` Bridge

This module establishes the semantic theory of finite-trace `PLTL` (`arXiv:2607.05062`,
Definition 2, `main.tex:203-242`; Sections 3.2, 4.1, and 4.3, `main.tex:334-353, 406-410, 462-475`)
and connects its `{□, ◇, □⁻¹, ◇⁻¹}` fragment directly to upstream `Cslib.Logic.Modal.BTL`.

## Main results

- `Papers.arxiv_2607_05062.not_satisfies_previous_firstIdx`: Strong previous `○⁻¹φ` is false at
  the initial state `0` (Section 4.3, `main.tex:475`), paired with `not_satisfies_next_lastIdx`.
- `Papers.arxiv_2607_05062.equiv_globally_not_eventually_neg`,
  `equiv_historically_not_once_neg`, `satisfies_until_iff_expand`, `satisfies_since_iff_expand`:
  Finite-trace dualities and one-step temporal expansion laws.
- `Papers.arxiv_2607_05062.satisfies_reverse_dual_iff`: Time-reversal symmetry swapping future
  and past modalities over `FiniteTrace.reverse`.
- `Papers.arxiv_2607_05062.satisfies_extend_iff_of_isPast`,
  `satisfies_updateAt_previous_iff_of_isPast`, `not_globally_extend_invariant`: Prefix locality of
  the past fragment, invariance of `○⁻¹φ` under current-turn edits, and failure of arbitrary
  extension invariance for `□p` (Section 3.2, `main.tex:335, 351-352`).
- `Papers.arxiv_2607_05062.evalBool` and `evalBool_eq_true_iff`: Computable syntax-tree
  evaluator on finite traces (Section 4.3, `main.tex:466, 472`) proved sound and complete against
  `Satisfies`.
- `Papers.arxiv_2607_05062.satisfies_iff_btl`: Exact semantic equivalence between finite-trace
  `PLTL` on `Formula.IsBTL` and upstream `Cslib.Logic.Modal.BTL`.
-/

public section

namespace Papers.arxiv_2607_05062

universe u

section BoundaryAndDuality

variable {AP : Type u}

/-- At the initial state `0` of any finite trace, `○⁻¹φ` is false (Section 4.3,
`main.tex:475`). -/
@[simp]
theorem not_satisfies_previous_firstIdx (σ : FiniteTrace AP) (φ : Formula AP) :
    ¬ Satisfies σ σ.firstIdx (.previous φ) := by
  rw [satisfies_previous]
  rintro ⟨h0, _⟩
  rw [FiniteTrace.firstIdx_val] at h0
  exact Nat.lt_irrefl 0 h0

/-- At the final state `n - 1` of any finite trace, `○φ` is false (strong next semantics,
Definition 2, `main.tex:223-224`). -/
@[simp]
theorem not_satisfies_next_lastIdx (σ : FiniteTrace AP) (φ : Formula AP) :
    ¬ Satisfies σ σ.lastIdx (.next φ) := by
  rw [satisfies_next]
  rintro ⟨h, _⟩
  have hpos := σ.length_pos
  simp only [FiniteTrace.lastIdx_val] at h
  omega

/-- Conjunction is associative under finite-trace `PLTL` semantics. -/
theorem satisfies_conj_assoc (σ : FiniteTrace AP) (i : Fin σ.length) (φ ψ χ : Formula AP) :
    Satisfies σ i ((φ.conj ψ).conj χ) ↔ Satisfies σ i (φ.conj (ψ.conj χ)) := by
  simp only [satisfies_conj, and_assoc]

/-- Semantic equivalence witnessing associativity of conjunction. -/
theorem equiv_conj_assoc (φ ψ χ : Formula AP) :
    Equiv ((φ.conj ψ).conj χ) (φ.conj (ψ.conj χ)) :=
  equiv_iff.mpr fun σ i ↦ satisfies_conj_assoc σ i φ ψ χ

/-- Duality between globally `□φ` and eventually `¬◇¬φ`. -/
theorem satisfies_globally_iff_not_eventually_neg (σ : FiniteTrace AP) (i : Fin σ.length)
    (φ : Formula AP) :
    Satisfies σ i (.globally φ) ↔ Satisfies σ i (.neg (.eventually (.neg φ))) := by
  classical
  simp only [satisfies_globally, satisfies_neg, satisfies_eventually, not_exists, not_and,
    not_not]

/-- Semantic equivalence `□φ ≡ ¬◇¬φ`. -/
theorem equiv_globally_not_eventually_neg (φ : Formula AP) :
    Equiv (.globally φ) (.neg (.eventually (.neg φ))) :=
  equiv_iff.mpr fun σ i ↦ satisfies_globally_iff_not_eventually_neg σ i φ

/-- Duality between eventually `◇φ` and globally `¬□¬φ`. -/
theorem satisfies_eventually_iff_not_globally_neg (σ : FiniteTrace AP) (i : Fin σ.length)
    (φ : Formula AP) :
    Satisfies σ i (.eventually φ) ↔ Satisfies σ i (.neg (.globally (.neg φ))) := by
  classical
  simp only [satisfies_eventually, satisfies_neg, satisfies_globally, not_forall, not_not,
    exists_prop]

/-- Semantic equivalence `◇φ ≡ ¬□¬φ`. -/
theorem equiv_eventually_not_globally_neg (φ : Formula AP) :
    Equiv (.eventually φ) (.neg (.globally (.neg φ))) :=
  equiv_iff.mpr fun σ i ↦ satisfies_eventually_iff_not_globally_neg σ i φ

/-- Duality between historically `□⁻¹φ` and once `¬◇⁻¹¬φ`. -/
theorem satisfies_historically_iff_not_once_neg (σ : FiniteTrace AP) (i : Fin σ.length)
    (φ : Formula AP) :
    Satisfies σ i (.historically φ) ↔ Satisfies σ i (.neg (.once (.neg φ))) := by
  classical
  simp only [satisfies_historically, satisfies_neg, satisfies_once, not_exists, not_and, not_not]

/-- Semantic equivalence `□⁻¹φ ≡ ¬◇⁻¹¬φ`. -/
theorem equiv_historically_not_once_neg (φ : Formula AP) :
    Equiv (.historically φ) (.neg (.once (.neg φ))) :=
  equiv_iff.mpr fun σ i ↦ satisfies_historically_iff_not_once_neg σ i φ

/-- Duality between once `◇⁻¹φ` and historically `¬□⁻¹¬φ`. -/
theorem satisfies_once_iff_not_historically_neg (σ : FiniteTrace AP) (i : Fin σ.length)
    (φ : Formula AP) :
    Satisfies σ i (.once φ) ↔ Satisfies σ i (.neg (.historically (.neg φ))) := by
  classical
  simp only [satisfies_once, satisfies_neg, satisfies_historically, not_forall, not_not,
    exists_prop]

/-- Semantic equivalence `◇⁻¹φ ≡ ¬□⁻¹¬φ`. -/
theorem equiv_once_not_historically_neg (φ : Formula AP) :
    Equiv (.once φ) (.neg (.historically (.neg φ))) :=
  equiv_iff.mpr fun σ i ↦ satisfies_once_iff_not_historically_neg σ i φ

/-- Eventually `◇φ` is expressible via until using any tautology `p ∨ ¬p`. -/
theorem satisfies_eventually_iff_until_taut (σ : FiniteTrace AP) (i : Fin σ.length)
    (p : AP) (φ : Formula AP) :
    Satisfies σ i (.eventually φ) ↔
      Satisfies σ i (.until (.disj (.atom p) (.neg (.atom p))) φ) := by
  classical
  simp only [satisfies_eventually, satisfies_until, satisfies_disj, satisfies_atom, satisfies_neg]
  constructor
  · rintro ⟨j, hij, hφ⟩
    exact ⟨j, hij, hφ, fun k _ _ ↦ em (p ∈ σ.state k)⟩
  · rintro ⟨j, hij, hφ, _⟩
    exact ⟨j, hij, hφ⟩

/-- Once `◇⁻¹φ` is expressible via since using any tautology `p ∨ ¬p`. -/
theorem satisfies_once_iff_since_taut (σ : FiniteTrace AP) (i : Fin σ.length)
    (p : AP) (φ : Formula AP) :
    Satisfies σ i (.once φ) ↔
      Satisfies σ i (.since (.disj (.atom p) (.neg (.atom p))) φ) := by
  classical
  simp only [satisfies_once, satisfies_since, satisfies_disj, satisfies_atom, satisfies_neg]
  constructor
  · rintro ⟨j, hji, hφ⟩
    exact ⟨j, hji, hφ, fun k _ _ ↦ em (p ∈ σ.state k)⟩
  · rintro ⟨j, hji, hφ, _⟩
    exact ⟨j, hji, hφ⟩

/-- If `φ` holds at `i`, then `□◇⁻¹φ` holds at `i` (every future position sees `φ` in its past). -/
theorem satisfies_globally_once_of_satisfies (σ : FiniteTrace AP) (i : Fin σ.length)
    (φ : Formula AP) (h : Satisfies σ i φ) :
    Satisfies σ i (.globally (.once φ)) := by
  rw [satisfies_globally]
  intro j hij
  rw [satisfies_once]
  exact ⟨i, hij, h⟩

/-- If `φ` holds at `i`, then `□⁻¹◇φ` holds at `i` (every past position sees `φ` in its future). -/
theorem satisfies_historically_eventually_of_satisfies (σ : FiniteTrace AP) (i : Fin σ.length)
    (φ : Formula AP) (h : Satisfies σ i φ) :
    Satisfies σ i (.historically (.eventually φ)) := by
  rw [satisfies_historically]
  intro j hji
  rw [satisfies_eventually]
  exact ⟨i, hji, h⟩

end BoundaryAndDuality

section ExpansionLaws

variable {AP : Type u}

/-- One-step temporal expansion of until: `φ U ψ ↔ ψ ∨ (φ ∧ ○(φ U ψ))`. -/
theorem satisfies_until_iff_expand (σ : FiniteTrace AP) (i : Fin σ.length) (φ ψ : Formula AP) :
    Satisfies σ i (.until φ ψ) ↔
      Satisfies σ i ψ ∨ (Satisfies σ i φ ∧ Satisfies σ i (.next (.until φ ψ))) := by
  rw [satisfies_until, satisfies_next]
  constructor
  · rintro ⟨j, hij, hψ, hφ⟩
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact Or.inl hψ
    · refine Or.inr ⟨hφ i le_rfl hlt, ?_⟩
      have hsucc : i.val + 1 < σ.length := by
        have hltv : i.val < j.val := hlt
        have hj : j.val < σ.length := j.isLt
        omega
      refine ⟨hsucc, ?_⟩
      rw [satisfies_until]
      refine ⟨j, ?_, hψ, fun k hk1 hk2 ↦ hφ k ?_ hk2⟩
      · change i.val + 1 ≤ j.val
        have hltv : i.val < j.val := hlt
        omega
      · change i.val ≤ k.val
        have hk1v : i.val + 1 ≤ k.val := hk1
        omega
  · rintro (hψ | ⟨hφi, hsucc, hnext⟩)
    · exact ⟨i, le_rfl, hψ, fun k hik hki ↦ (not_lt_of_ge hik hki).elim⟩
    · rw [satisfies_until] at hnext
      rcases hnext with ⟨j, hij, hψ, hφ⟩
      refine ⟨j, ?_, hψ, fun k hik hkj ↦ ?_⟩
      · change i.val ≤ j.val
        have hijv : i.val + 1 ≤ j.val := hij
        omega
      · rcases eq_or_lt_of_le hik with rfl | hlt
        · exact hφi
        · refine hφ k ?_ hkj
          change i.val + 1 ≤ k.val
          have hltv : i.val < k.val := hlt
          omega

/-- One-step temporal expansion of since: `φ S ψ ↔ ψ ∨ (φ ∧ ○⁻¹(φ S ψ))`. -/
theorem satisfies_since_iff_expand (σ : FiniteTrace AP) (i : Fin σ.length) (φ ψ : Formula AP) :
    Satisfies σ i (.since φ ψ) ↔
      Satisfies σ i ψ ∨ (Satisfies σ i φ ∧ Satisfies σ i (.previous (.since φ ψ))) := by
  rw [satisfies_since, satisfies_previous]
  constructor
  · rintro ⟨j, hji, hψ, hφ⟩
    rcases eq_or_lt_of_le hji with rfl | hlt
    · exact Or.inl hψ
    · refine Or.inr ⟨hφ i hlt le_rfl, ?_⟩
      have hpos : 0 < i.val := by
        have hltv : j.val < i.val := hlt
        omega
      refine ⟨hpos, ?_⟩
      rw [satisfies_since]
      refine ⟨j, ?_, hψ, fun k hk1 hk2 ↦ hφ k hk1 ?_⟩
      · change j.val ≤ i.val - 1
        have hltv : j.val < i.val := hlt
        omega
      · change k.val ≤ i.val
        have hk2v : k.val ≤ i.val - 1 := hk2
        omega
  · rintro (hψ | ⟨hφi, hpos, hprev⟩)
    · exact ⟨i, le_rfl, hψ, fun k hik hki ↦ (not_lt_of_ge hki hik).elim⟩
    · rw [satisfies_since] at hprev
      rcases hprev with ⟨j, hji, hψ, hφ⟩
      refine ⟨j, ?_, hψ, fun k hjk hki ↦ ?_⟩
      · change j.val ≤ i.val
        have hjiv : j.val ≤ i.val - 1 := hji
        omega
      · rcases eq_or_lt_of_le hki with rfl | hlt
        · exact hφi
        · refine hφ k hjk ?_
          change k.val ≤ i.val - 1
          have hltv : k.val < i.val := hlt
          omega

/-- One-step expansion of globally `□φ` on a finite trace. -/
theorem satisfies_globally_iff_expand (σ : FiniteTrace AP) (i : Fin σ.length) (φ : Formula AP) :
    Satisfies σ i (.globally φ) ↔
      Satisfies σ i φ ∧ ∀ h : i.val + 1 < σ.length, Satisfies σ ⟨i.val + 1, h⟩ (.globally φ) := by
  simp only [satisfies_globally]
  constructor
  · intro h
    refine ⟨h i le_rfl, fun hsucc j hj ↦ h j ?_⟩
    change i.val ≤ j.val
    have hjv : i.val + 1 ≤ j.val := hj
    omega
  · rintro ⟨hφ, hnext⟩ j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact hφ
    · have hsucc : i.val + 1 < σ.length := by
        have hltv : i.val < j.val := hlt
        have hj : j.val < σ.length := j.isLt
        omega
      refine hnext hsucc j ?_
      change i.val + 1 ≤ j.val
      have hltv : i.val < j.val := hlt
      omega

/-- One-step expansion of eventually: `◇φ ↔ φ ∨ ○(◇φ)`. -/
theorem satisfies_eventually_iff_expand (σ : FiniteTrace AP) (i : Fin σ.length) (φ : Formula AP) :
    Satisfies σ i (.eventually φ) ↔
      Satisfies σ i φ ∨ Satisfies σ i (.next (.eventually φ)) := by
  rw [satisfies_eventually, satisfies_next]
  constructor
  · rintro ⟨j, hij, hφ⟩
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact Or.inl hφ
    · have hsucc : i.val + 1 < σ.length := by
        have hltv : i.val < j.val := hlt
        have hj : j.val < σ.length := j.isLt
        omega
      refine Or.inr ⟨hsucc, ?_⟩
      rw [satisfies_eventually]
      refine ⟨j, ?_, hφ⟩
      change i.val + 1 ≤ j.val
      have hltv : i.val < j.val := hlt
      omega
  · rintro (hφ | ⟨_, hnext⟩)
    · exact ⟨i, le_rfl, hφ⟩
    · rw [satisfies_eventually] at hnext
      rcases hnext with ⟨j, hij, hφ⟩
      refine ⟨j, ?_, hφ⟩
      change i.val ≤ j.val
      have hijv : i.val + 1 ≤ j.val := hij
      omega

/-- One-step expansion of historically `□⁻¹φ` on a finite trace. -/
theorem satisfies_historically_iff_expand (σ : FiniteTrace AP) (i : Fin σ.length)
    (φ : Formula AP) :
    Satisfies σ i (.historically φ) ↔
      Satisfies σ i φ ∧
        ∀ _ : 0 < i.val,
          Satisfies σ ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
            (.historically φ) := by
  simp only [satisfies_historically]
  constructor
  · intro h
    refine ⟨h i le_rfl, fun _ j hj ↦ h j ?_⟩
    change j.val ≤ i.val
    have hjv : j.val ≤ i.val - 1 := hj
    omega
  · rintro ⟨hφ, hprev⟩ j hji
    rcases eq_or_lt_of_le hji with rfl | hlt
    · exact hφ
    · have hpos : 0 < i.val := by
        have hltv : j.val < i.val := hlt
        omega
      refine hprev hpos j ?_
      change j.val ≤ i.val - 1
      have hltv : j.val < i.val := hlt
      omega

/-- One-step expansion of once: `◇⁻¹φ ↔ φ ∨ ○⁻¹(◇⁻¹φ)`. -/
theorem satisfies_once_iff_expand (σ : FiniteTrace AP) (i : Fin σ.length) (φ : Formula AP) :
    Satisfies σ i (.once φ) ↔
      Satisfies σ i φ ∨ Satisfies σ i (.previous (.once φ)) := by
  rw [satisfies_once, satisfies_previous]
  constructor
  · rintro ⟨j, hji, hφ⟩
    rcases eq_or_lt_of_le hji with rfl | hlt
    · exact Or.inl hφ
    · have hpos : 0 < i.val := by
        have hltv : j.val < i.val := hlt
        omega
      refine Or.inr ⟨hpos, ?_⟩
      rw [satisfies_once]
      refine ⟨j, ?_, hφ⟩
      change j.val ≤ i.val - 1
      have hltv : j.val < i.val := hlt
      omega
  · rintro (hφ | ⟨_, hprev⟩)
    · exact ⟨i, le_rfl, hφ⟩
    · rw [satisfies_once] at hprev
      rcases hprev with ⟨j, hji, hφ⟩
      refine ⟨j, ?_, hφ⟩
      change j.val ≤ i.val
      have hjiv : j.val ≤ i.val - 1 := hji
      omega

end ExpansionLaws

section TimeReversal

variable {AP : Type u}

/-- Temporal duality on `PLTL` formulas, swapping every future modality with its corresponding
past modality (`○ ↔ ○⁻¹`, `□ ↔ □⁻¹`, `◇ ↔ ◇⁻¹`, `U ↔ S`). -/
def Formula.dual : Formula AP → Formula AP
  | .atom p => .atom p
  | .neg φ => .neg φ.dual
  | .conj φ ψ => .conj φ.dual ψ.dual
  | .disj φ ψ => .disj φ.dual ψ.dual
  | .iff φ ψ => .iff φ.dual ψ.dual
  | .next φ => .previous φ.dual
  | .globally φ => .historically φ.dual
  | .eventually φ => .once φ.dual
  | .until φ ψ => .since φ.dual ψ.dual
  | .previous φ => .next φ.dual
  | .historically φ => .globally φ.dual
  | .once φ => .eventually φ.dual
  | .since φ ψ => .until φ.dual ψ.dual

/-- Temporal duality is an involution on `PLTL` formulas. -/
@[simp]
theorem Formula.dual_involutive (φ : Formula AP) : φ.dual.dual = φ := by
  induction φ with
  | atom _ => rfl
  | neg _ ih => simp [Formula.dual, ih]
  | conj _ _ ih1 ih2 => simp [Formula.dual, ih1, ih2]
  | disj _ _ ih1 ih2 => simp [Formula.dual, ih1, ih2]
  | iff _ _ ih1 ih2 => simp [Formula.dual, ih1, ih2]
  | next _ ih => simp [Formula.dual, ih]
  | globally _ ih => simp [Formula.dual, ih]
  | eventually _ ih => simp [Formula.dual, ih]
  | «until» _ _ ih1 ih2 => simp [Formula.dual, ih1, ih2]
  | previous _ ih => simp [Formula.dual, ih]
  | historically _ ih => simp [Formula.dual, ih]
  | once _ ih => simp [Formula.dual, ih]
  | since _ _ ih1 ih2 => simp [Formula.dual, ih1, ih2]

private lemma revIdx_le_iff (σ : FiniteTrace AP) (i j : Fin σ.length) :
    σ.revIdx j ≤ σ.revIdx i ↔ i ≤ j := by
  simp only [Fin.le_def, FiniteTrace.revIdx_val]
  have hi := i.isLt
  have hj := j.isLt
  omega

private lemma revIdx_lt_iff (σ : FiniteTrace AP) (i j : Fin σ.length) :
    σ.revIdx j < σ.revIdx i ↔ i < j := by
  simp only [Fin.lt_def, FiniteTrace.revIdx_val]
  have hi := i.isLt
  have hj := j.isLt
  omega

private lemma exists_revIdx_eq (σ : FiniteTrace AP) (k : Fin σ.reverse.length) :
    ∃ j : Fin σ.length, σ.revIdx j = k := by
  have hk : k.val < σ.length := by simpa [FiniteTrace.length_reverse] using k.isLt
  refine ⟨⟨σ.length - 1 - k.val, by omega⟩, Fin.ext ?_⟩
  simp only [FiniteTrace.revIdx_val]
  omega

/-- Time-reversal symmetry of finite-trace `PLTL`: reversing a trace and dualizing future and past
modalities preserves satisfaction. -/
theorem satisfies_reverse_dual_iff (σ : FiniteTrace AP) (i : Fin σ.length) (φ : Formula AP) :
    Satisfies σ.reverse (σ.revIdx i) φ.dual ↔ Satisfies σ i φ := by
  induction φ generalizing i with
  | atom p =>
    simp [Formula.dual]
  | neg φ ih =>
    simp [Formula.dual, ih]
  | conj φ ψ ih1 ih2 =>
    simp only [Formula.dual, satisfies_conj, ih1, ih2]
  | disj φ ψ ih1 ih2 =>
    simp only [Formula.dual, satisfies_disj, ih1, ih2]
  | iff φ ψ ih1 ih2 =>
    simp only [Formula.dual, satisfies_iff, ih1, ih2]
  | next φ ih =>
    simp only [Formula.dual, satisfies_previous, satisfies_next, FiniteTrace.revIdx_val]
    constructor
    · rintro ⟨hpos, hsat⟩
      have hi := i.isLt
      have hsucc : i.val + 1 < σ.length := by omega
      refine ⟨hsucc, (ih ⟨i.val + 1, hsucc⟩).mp ?_⟩
      convert hsat using 2
      simp only [FiniteTrace.revIdx_val]
      omega
    · rintro ⟨hsucc, hsat⟩
      have hi := i.isLt
      have hpos : 0 < σ.length - 1 - i.val := by omega
      refine ⟨hpos, ?_⟩
      have h' := (ih ⟨i.val + 1, hsucc⟩).mpr hsat
      convert h' using 2
      simp only [FiniteTrace.revIdx_val]
      omega
  | globally φ ih =>
    simp only [Formula.dual, satisfies_historically, satisfies_globally]
    constructor
    · intro h j hij
      exact (ih j).mp (h (σ.revIdx j) ((revIdx_le_iff σ i j).mpr hij))
    · intro h k hki
      rcases exists_revIdx_eq σ k with ⟨j, rfl⟩
      exact (ih j).mpr (h j ((revIdx_le_iff σ i j).mp hki))
  | eventually φ ih =>
    simp only [Formula.dual, satisfies_once, satisfies_eventually]
    constructor
    · rintro ⟨k, hki, hsat⟩
      rcases exists_revIdx_eq σ k with ⟨j, rfl⟩
      exact ⟨j, (revIdx_le_iff σ i j).mp hki, (ih j).mp hsat⟩
    · rintro ⟨j, hij, hsat⟩
      exact ⟨σ.revIdx j, (revIdx_le_iff σ i j).mpr hij, (ih j).mpr hsat⟩
  | «until» φ ψ ih1 ih2 =>
    simp only [Formula.dual, satisfies_since, satisfies_until]
    constructor
    · rintro ⟨k, hki, hψ, hφ⟩
      rcases exists_revIdx_eq σ k with ⟨j, rfl⟩
      refine ⟨j, (revIdx_le_iff σ i j).mp hki, (ih2 j).mp hψ, fun m him hmj ↦ ?_⟩
      exact (ih1 m).mp (hφ (σ.revIdx m) ((revIdx_lt_iff σ m j).mpr hmj)
        ((revIdx_le_iff σ i m).mpr him))
    · rintro ⟨j, hij, hψ, hφ⟩
      refine ⟨σ.revIdx j, (revIdx_le_iff σ i j).mpr hij, (ih2 j).mpr hψ, fun r hr1 hr2 ↦ ?_⟩
      rcases exists_revIdx_eq σ r with ⟨m, rfl⟩
      exact (ih1 m).mpr (hφ m ((revIdx_le_iff σ i m).mp hr2) ((revIdx_lt_iff σ m j).mp hr1))
  | previous φ ih =>
    simp only [Formula.dual, satisfies_next, satisfies_previous, FiniteTrace.revIdx_val,
      FiniteTrace.length_reverse]
    constructor
    · rintro ⟨hsucc, hsat⟩
      have hi := i.isLt
      have hpos : 0 < i.val := by omega
      refine ⟨hpos, (ih ⟨i.val - 1, by omega⟩).mp ?_⟩
      convert hsat using 2
      simp only [FiniteTrace.revIdx_val]
      omega
    · rintro ⟨hpos, hsat⟩
      have hi := i.isLt
      have hsucc : σ.length - 1 - i.val + 1 < σ.length := by omega
      refine ⟨hsucc, ?_⟩
      have h' := (ih ⟨i.val - 1, by omega⟩).mpr hsat
      convert h' using 2
      simp only [FiniteTrace.revIdx_val]
      omega
  | historically φ ih =>
    simp only [Formula.dual, satisfies_globally, satisfies_historically]
    constructor
    · intro h j hji
      exact (ih j).mp (h (σ.revIdx j) ((revIdx_le_iff σ j i).mpr hji))
    · intro h k hik
      rcases exists_revIdx_eq σ k with ⟨j, rfl⟩
      exact (ih j).mpr (h j ((revIdx_le_iff σ j i).mp hik))
  | once φ ih =>
    simp only [Formula.dual, satisfies_eventually, satisfies_once]
    constructor
    · rintro ⟨k, hik, hsat⟩
      rcases exists_revIdx_eq σ k with ⟨j, rfl⟩
      exact ⟨j, (revIdx_le_iff σ j i).mp hik, (ih j).mp hsat⟩
    · rintro ⟨j, hji, hsat⟩
      exact ⟨σ.revIdx j, (revIdx_le_iff σ j i).mpr hji, (ih j).mpr hsat⟩
  | since φ ψ ih1 ih2 =>
    simp only [Formula.dual, satisfies_until, satisfies_since]
    constructor
    · rintro ⟨k, hik, hψ, hφ⟩
      rcases exists_revIdx_eq σ k with ⟨j, rfl⟩
      refine ⟨j, (revIdx_le_iff σ j i).mp hik, (ih2 j).mp hψ, fun m hjm hmi ↦ ?_⟩
      exact (ih1 m).mp (hφ (σ.revIdx m) ((revIdx_le_iff σ m i).mpr hmi)
        ((revIdx_lt_iff σ j m).mpr hjm))
    · rintro ⟨j, hji, hψ, hφ⟩
      refine ⟨σ.revIdx j, (revIdx_le_iff σ j i).mpr hji, (ih2 j).mpr hψ, fun r hr1 hr2 ↦ ?_⟩
      rcases exists_revIdx_eq σ r with ⟨m, rfl⟩
      exact (ih1 m).mpr (hφ m ((revIdx_lt_iff σ j m).mp hr2) ((revIdx_le_iff σ m i).mp hr1))

end TimeReversal

section FragmentsAndLocality

variable {AP : Type u}

/-- Every propositional formula belongs to the past fragment. -/
theorem Formula.IsPropositional.isPast {φ : Formula AP} (h : φ.IsPropositional) : φ.IsPast := by
  induction h with
  | atom p => exact .atom p
  | neg _ ih => exact .neg ih
  | conj _ _ ih1 ih2 => exact .conj ih1 ih2
  | disj _ _ ih1 ih2 => exact .disj ih1 ih2
  | iff _ _ ih1 ih2 => exact .iff ih1 ih2

/-- Every propositional formula belongs to the future fragment. -/
theorem Formula.IsPropositional.isFuture {φ : Formula AP} (h : φ.IsPropositional) :
    φ.IsFuture := by
  induction h with
  | atom p => exact .atom p
  | neg _ ih => exact .neg ih
  | conj _ _ ih1 ih2 => exact .conj ih1 ih2
  | disj _ _ ih1 ih2 => exact .disj ih1 ih2
  | iff _ _ ih1 ih2 => exact .iff ih1 ih2

/-- Every propositional formula belongs to the BTL fragment. -/
theorem Formula.IsPropositional.isBTL {φ : Formula AP} (h : φ.IsPropositional) : φ.IsBTL := by
  induction h with
  | atom p => exact .atom p
  | neg _ ih => exact .neg ih
  | conj _ _ ih1 ih2 => exact .conj ih1 ih2
  | disj _ _ ih1 ih2 => exact .disj ih1 ih2
  | iff _ _ ih1 ih2 => exact .iff ih1 ih2

/-- Every BTL formula belongs to the `until`/`since`-free *Tempus fugit* game fragment. -/
theorem Formula.IsBTL.isGameFragment {φ : Formula AP} (h : φ.IsBTL) : φ.IsGameFragment := by
  induction h with
  | atom p => exact .atom p
  | neg _ ih => exact .neg ih
  | conj _ _ ih1 ih2 => exact .conj ih1 ih2
  | disj _ _ ih1 ih2 => exact .disj ih1 ih2
  | iff _ _ ih1 ih2 => exact .iff ih1 ih2
  | globally _ ih => exact .globally ih
  | eventually _ ih => exact .eventually ih
  | historically _ ih => exact .historically ih
  | once _ ih => exact .once ih

/-- Every propositional formula belongs to the game fragment. -/
theorem Formula.IsPropositional.isGameFragment {φ : Formula AP} (h : φ.IsPropositional) :
    φ.IsGameFragment :=
  h.isBTL.isGameFragment

/-- Propositional formulas depend only on the valuation at the current position `i`. -/
theorem satisfies_iff_of_isPropositional {φ : Formula AP} (hφ : φ.IsPropositional)
    {σ τ : FiniteTrace AP} {i : Fin σ.length} {j : Fin τ.length}
    (hst : σ.state i = τ.state j) :
    Satisfies σ i φ ↔ Satisfies τ j φ := by
  induction hφ with
  | atom p =>
    simp [hst]
  | neg _ ih =>
    simp [ih]
  | conj _ _ ih1 ih2 =>
    simp only [satisfies_conj, ih1, ih2]
  | disj _ _ ih1 ih2 =>
    simp only [satisfies_disj, ih1, ih2]
  | iff _ _ ih1 ih2 =>
    simp only [satisfies_iff, ih1, ih2]

/-- Past formulas depend only on the prefix of the trace up to the current position `i`. -/
theorem satisfies_iff_of_isPast {φ : Formula AP} (hφ : φ.IsPast)
    {σ τ : FiniteTrace AP} {i : Fin σ.length} {j : Fin τ.length}
    (hij : i.val = j.val)
    (hpre : ∀ (k : Fin σ.length) (m : Fin τ.length),
      k ≤ i → k.val = m.val → σ.state k = τ.state m) :
    Satisfies σ i φ ↔ Satisfies τ j φ := by
  induction hφ generalizing i j with
  | atom p =>
    simp [hpre i j le_rfl hij]
  | neg _ ih =>
    simp [ih hij hpre]
  | conj _ _ ih1 ih2 =>
    simp only [satisfies_conj, ih1 hij hpre, ih2 hij hpre]
  | disj _ _ ih1 ih2 =>
    simp only [satisfies_disj, ih1 hij hpre, ih2 hij hpre]
  | iff _ _ ih1 ih2 =>
    simp only [satisfies_iff, ih1 hij hpre, ih2 hij hpre]
  | previous _ ih =>
    rw [satisfies_previous, satisfies_previous]
    constructor
    · rintro ⟨hpos, hsat⟩
      refine ⟨by omega, (ih (i := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)
        (j := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩) ?_ ?_).mp hsat⟩
      · simp [hij]
      · intro k m hk hkm
        exact hpre k m (le_trans hk (Nat.sub_le _ _)) hkm
    · rintro ⟨hpos, hsat⟩
      refine ⟨by omega, (ih (i := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)
        (j := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩) ?_ ?_).mpr hsat⟩
      · simp [hij]
      · intro k m hk hkm
        exact hpre k m (le_trans hk (Nat.sub_le _ _)) hkm
  | historically _ ih =>
    simp only [satisfies_historically]
    constructor
    · intro h m hmj
      have hmσ : m.val < σ.length := by
        have h1 : m.val ≤ j.val := hmj
        have h2 : i.val < σ.length := i.isLt
        omega
      let k : Fin σ.length := ⟨m.val, hmσ⟩
      have hki : k ≤ i := by
        change m.val ≤ i.val
        have h1 : m.val ≤ j.val := hmj
        omega
      exact (ih (i := k) (j := m) rfl (fun a b ha hab ↦ hpre a b (le_trans ha hki) hab)).mp
        (h k hki)
    · intro h k hki
      have hkτ : k.val < τ.length := by
        have h1 : k.val ≤ i.val := hki
        have h2 : j.val < τ.length := j.isLt
        omega
      let m : Fin τ.length := ⟨k.val, hkτ⟩
      have hmj : m ≤ j := by
        change k.val ≤ j.val
        have h1 : k.val ≤ i.val := hki
        omega
      exact (ih (i := k) (j := m) rfl (fun a b ha hab ↦ hpre a b (le_trans ha hki) hab)).mpr
        (h m hmj)
  | once _ ih =>
    simp only [satisfies_once]
    constructor
    · rintro ⟨k, hki, hsat⟩
      have hkτ : k.val < τ.length := by
        have h1 : k.val ≤ i.val := hki
        have h2 : j.val < τ.length := j.isLt
        omega
      let m : Fin τ.length := ⟨k.val, hkτ⟩
      have hmj : m ≤ j := by
        change k.val ≤ j.val
        have h1 : k.val ≤ i.val := hki
        omega
      exact ⟨m, hmj, (ih (i := k) (j := m) rfl
        (fun a b ha hab ↦ hpre a b (le_trans ha hki) hab)).mp hsat⟩
    · rintro ⟨m, hmj, hsat⟩
      have hmσ : m.val < σ.length := by
        have h1 : m.val ≤ j.val := hmj
        have h2 : i.val < σ.length := i.isLt
        omega
      let k : Fin σ.length := ⟨m.val, hmσ⟩
      have hki : k ≤ i := by
        change m.val ≤ i.val
        have h1 : m.val ≤ j.val := hmj
        omega
      exact ⟨k, hki, (ih (i := k) (j := m) rfl
        (fun a b ha hab ↦ hpre a b (le_trans ha hki) hab)).mpr hsat⟩
  | since _ _ ih1 ih2 =>
    simp only [satisfies_since]
    constructor
    · rintro ⟨k, hki, hψ, hφ⟩
      have hkτ : k.val < τ.length := by
        have h1 : k.val ≤ i.val := hki
        have h2 : j.val < τ.length := j.isLt
        omega
      let m : Fin τ.length := ⟨k.val, hkτ⟩
      have hmj : m ≤ j := by
        change k.val ≤ j.val
        have h1 : k.val ≤ i.val := hki
        omega
      refine ⟨m, hmj, (ih2 (i := k) (j := m) rfl
        (fun a b ha hab ↦ hpre a b (le_trans ha hki) hab)).mp hψ, fun r hmr hrj ↦ ?_⟩
      have hrσ : r.val < σ.length := by
        have h1 : r.val ≤ j.val := hrj
        have h2 : i.val < σ.length := i.isLt
        omega
      let q : Fin σ.length := ⟨r.val, hrσ⟩
      have hkq : k < q := hmr
      have hqi : q ≤ i := by
        change r.val ≤ i.val
        have h1 : r.val ≤ j.val := hrj
        omega
      exact (ih1 (i := q) (j := r) rfl
        (fun a b ha hab ↦ hpre a b (le_trans ha hqi) hab)).mp (hφ q hkq hqi)
    · rintro ⟨m, hmj, hψ, hφ⟩
      have hmσ : m.val < σ.length := by
        have h1 : m.val ≤ j.val := hmj
        have h2 : i.val < σ.length := i.isLt
        omega
      let k : Fin σ.length := ⟨m.val, hmσ⟩
      have hki : k ≤ i := by
        change m.val ≤ i.val
        have h1 : m.val ≤ j.val := hmj
        omega
      refine ⟨k, hki, (ih2 (i := k) (j := m) rfl
        (fun a b ha hab ↦ hpre a b (le_trans ha hki) hab)).mpr hψ, fun q hkq hqi ↦ ?_⟩
      have hqτ : q.val < τ.length := by
        have h1 : q.val ≤ i.val := hqi
        have h2 : j.val < τ.length := j.isLt
        omega
      let r : Fin τ.length := ⟨q.val, hqτ⟩
      have hmr : m < r := hkq
      have hrj : r ≤ j := by
        change q.val ≤ j.val
        have h1 : q.val ≤ i.val := hqi
        omega
      exact (ih1 (i := q) (j := r) rfl
        (fun a b ha hab ↦ hpre a b (le_trans ha hqi) hab)).mpr (hφ r hmr hrj)

/-- Pure-future formulas depend only on the suffix starting at the current position. -/
theorem satisfies_iff_of_isFuture {φ : Formula AP} (hφ : φ.IsFuture)
    {σ τ : FiniteTrace AP} {i : Fin σ.length} {j : Fin τ.length}
    (hlen : σ.length - i.val = τ.length - j.val)
    (hsuf : ∀ (k : Fin σ.length) (m : Fin τ.length),
      i ≤ k → j ≤ m → k.val - i.val = m.val - j.val → σ.state k = τ.state m) :
    Satisfies σ i φ ↔ Satisfies τ j φ := by
  have hdual : φ.dual.IsPast := by
    induction hφ with
    | atom p => exact .atom p
    | neg _ ih => exact .neg ih
    | conj _ _ ih1 ih2 => exact .conj ih1 ih2
    | disj _ _ ih1 ih2 => exact .disj ih1 ih2
    | iff _ _ ih1 ih2 => exact .iff ih1 ih2
    | next _ ih => exact .previous ih
    | globally _ ih => exact .historically ih
    | eventually _ ih => exact .once ih
    | «until» _ _ ih1 ih2 => exact .since ih1 ih2
  rw [← satisfies_reverse_dual_iff σ i φ, ← satisfies_reverse_dual_iff τ j φ]
  refine satisfies_iff_of_isPast hdual ?_ ?_
  · simp only [FiniteTrace.revIdx_val]
    have hi := i.isLt
    have hj := j.isLt
    omega
  · intro a b ha hab
    rcases exists_revIdx_eq σ a with ⟨k, rfl⟩
    rcases exists_revIdx_eq τ b with ⟨m, rfl⟩
    simp only [FiniteTrace.state_reverse_revIdx]
    have hik : i ≤ k := (revIdx_le_iff σ i k).mp ha
    have hjm : j ≤ m := by
      have ha' : (σ.revIdx k).val ≤ (σ.revIdx i).val := ha
      have hi := i.isLt
      have hj := j.isLt
      have hk := k.isLt
      have hm := m.isLt
      simp only [FiniteTrace.revIdx_val] at ha' hab
      change j.val ≤ m.val
      omega
    refine hsuf k m hik hjm ?_
    have hi := i.isLt
    have hj := j.isLt
    have hk := k.isLt
    have hm := m.isLt
    simp only [FiniteTrace.revIdx_val] at hab
    omega

/-- Any past-fragment formula is invariant under extending a finite trace with arbitrary future
states (Section 3.2, `main.tex:351-352`). -/
theorem satisfies_extend_iff_of_isPast {φ : Formula AP} (hφ : φ.IsPast)
    (σ : FiniteTrace AP) (ext : List (Set AP)) (i : Fin σ.length) :
    Satisfies (σ.extend ext) (σ.embedLeft ext i) φ ↔ Satisfies σ i φ := by
  refine (satisfies_iff_of_isPast (σ := σ) (τ := σ.extend ext) (i := i)
    (j := σ.embedLeft ext i) hφ (FiniteTrace.embedLeft_val σ ext i).symm ?_).symm
  intro k m _ hkm
  have hmeq : m = σ.embedLeft ext k := Fin.ext (by
    rw [FiniteTrace.embedLeft_val]
    exact hkm.symm)
  rw [hmeq, FiniteTrace.state_extend_embedLeft]

/-- Mutating only the current time step `i` does not change whether `○⁻¹φ` holds for any past
formula `φ` (Section 3.2, `main.tex:335`). -/
theorem satisfies_updateAt_previous_iff_of_isPast {φ : Formula AP} (hφ : φ.IsPast)
    (σ : FiniteTrace AP) (i : Fin σ.length) (s : Set AP) :
    Satisfies (σ.updateAt i s) (σ.updateAtIdx i s i) (.previous φ) ↔
      Satisfies σ i (.previous φ) := by
  simp only [satisfies_previous, FiniteTrace.updateAtIdx_val]
  constructor
  · rintro ⟨hpos, hsat⟩
    let iPrev : Fin σ.length := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    let jPrev : Fin (σ.updateAt i s).length :=
      ⟨i.val - 1, by rw [FiniteTrace.length_updateAt]; exact iPrev.isLt⟩
    refine ⟨hpos, (satisfies_iff_of_isPast (σ := σ) (τ := σ.updateAt i s)
      (i := iPrev) (j := jPrev) hφ rfl ?_).mpr hsat⟩
    intro k m hk hkm
    have hki : k ≠ i := by
      intro heq
      have hkv : k.val ≤ i.val - 1 := hk
      rw [heq] at hkv
      omega
    have hmeq : m = σ.updateAtIdx i s k := Fin.ext (by
      rw [FiniteTrace.updateAtIdx_val]
      exact hkm.symm)
    rw [hmeq, FiniteTrace.state_updateAt_ne σ i k s hki]
  · rintro ⟨hpos, hsat⟩
    let iPrev : Fin σ.length := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    let jPrev : Fin (σ.updateAt i s).length :=
      ⟨i.val - 1, by rw [FiniteTrace.length_updateAt]; exact iPrev.isLt⟩
    refine ⟨hpos, (satisfies_iff_of_isPast (σ := σ) (τ := σ.updateAt i s)
      (i := iPrev) (j := jPrev) hφ rfl ?_).mp hsat⟩
    intro k m hk hkm
    have hki : k ≠ i := by
      intro heq
      have hkv : k.val ≤ i.val - 1 := hk
      rw [heq] at hkv
      omega
    have hmeq : m = σ.updateAtIdx i s k := Fin.ext (by
      rw [FiniteTrace.updateAtIdx_val]
      exact hkm.symm)
    rw [hmeq, FiniteTrace.state_updateAt_ne σ i k s hki]

/-- Unlike past formulas, future `□p` is not invariant under arbitrary trace extension (explaining
why *Tempus fugit* uses default future values when extending traces, `main.tex:351-352`). -/
theorem not_globally_extend_invariant (p : AP) :
    ∃ (σ : FiniteTrace AP) (i : Fin σ.length) (ext : List (Set AP)),
      Satisfies σ i (.globally (.atom p)) ∧
        ¬ Satisfies (σ.extend ext) (σ.embedLeft ext i) (.globally (.atom p)) := by
  refine ⟨FiniteTrace.singleton {p}, (FiniteTrace.singleton {p}).firstIdx, [∅], ?_, ?_⟩
  · rw [satisfies_globally]
    intro j _
    simp
  · rw [satisfies_globally]
    intro h
    have h1 : 1 < (FiniteTrace.singleton {p} |>.extend [∅]).length := by
      simp
    have hmem := h ⟨1, h1⟩ (by simp [Fin.le_def])
    rw [satisfies_atom, FiniteTrace.state_extend_of_le _ _ _ (by simp)] at hmem
    simp at hmem

end FragmentsAndLocality

section ASTEvaluator

variable {AP : Type u}

/-- A finite trace with computable Boolean valuations at each state, representing the finite-trace
state sequence evaluated by the syntax-tree interpreter of Section 4.3 (`main.tex:466, 472`). -/
@[ext]
structure BoolTrace (AP : Type u) : Type u where
  /-- Non-empty list of Boolean valuations `AP → Bool`. -/
  states : List (AP → Bool)
  /-- Non-emptiness of the trace. -/
  nonempty : states ≠ []

namespace BoolTrace

/-- The length `n ≥ 1` of a `BoolTrace`. -/
@[expose]
def length (σ : BoolTrace AP) : ℕ := σ.states.length

/-- Valuation lookup at index `i`. -/
@[expose]
def state (σ : BoolTrace AP) (i : Fin σ.length) : AP → Bool :=
  σ.states[i.val]'(i.isLt)

/-- Convert a `BoolTrace` into a set-valued `FiniteTrace`. -/
def toFiniteTrace (σ : BoolTrace AP) : FiniteTrace AP :=
  ⟨σ.states.map fun v ↦ {p | v p = true}, by
    intro h
    exact σ.nonempty (List.map_eq_nil_iff.mp h)⟩

/-- The state list of `σ.toFiniteTrace` is obtained by mapping each Boolean valuation to its
truth set. -/
theorem toFiniteTrace_states (σ : BoolTrace AP) :
    σ.toFiniteTrace.states = σ.states.map fun v ↦ {p | v p = true} := by
  rfl

/-- `toFiniteTrace` preserves length. -/
@[simp]
theorem length_toFiniteTrace (σ : BoolTrace AP) : σ.toFiniteTrace.length = σ.length := by
  simp [toFiniteTrace, length]

/-- Transport a time index from `σ : BoolTrace AP` to `σ.toFiniteTrace`. -/
def toFiniteTraceIdx (σ : BoolTrace AP) (i : Fin σ.length) : Fin σ.toFiniteTrace.length :=
  i.cast (length_toFiniteTrace σ).symm

/-- `toFiniteTraceIdx` preserves the underlying index value. -/
@[simp]
theorem toFiniteTraceIdx_val (σ : BoolTrace AP) (i : Fin σ.length) :
    (σ.toFiniteTraceIdx i).val = i.val := by
  rfl

/-- Membership in `σ.toFiniteTrace.state` corresponds to Boolean truth in `σ.state`. -/
@[simp]
theorem mem_state_toFiniteTrace (σ : BoolTrace AP) (i : Fin σ.length) (p : AP) :
    p ∈ σ.toFiniteTrace.state (σ.toFiniteTraceIdx i) ↔ σ.state i p = true := by
  let s := σ.states.map fun v ↦ {q | v q = true}
  have hne : s ≠ [] := fun h ↦ σ.nonempty (List.map_eq_nil_iff.mp h)
  have hidx : i.val < s.length := by
    simp only [s, List.length_map]
    exact i.isLt
  have hst : σ.toFiniteTrace.state (σ.toFiniteTraceIdx i) =
      (FiniteTrace.mk s hne).state ⟨i.val, hidx⟩ := rfl
  have hmk := FiniteTrace.state_mk s hne ⟨i.val, hidx⟩
  rw [hst.trans hmk]
  simp only [s, List.getElem_map, Set.mem_ofPred_eq]
  rfl

end BoolTrace

/-- Computable syntax-tree evaluator for finite-trace `PLTL` formulas (Section 4.3,
`main.tex:466, 472`). -/
@[expose]
def evalBool (σ : BoolTrace AP) (i : Fin σ.length) : Formula AP → Bool
  | .atom p => σ.state i p
  | .neg φ => !(evalBool σ i φ)
  | .conj φ ψ => evalBool σ i φ && evalBool σ i ψ
  | .disj φ ψ => evalBool σ i φ || evalBool σ i ψ
  | .iff φ ψ => evalBool σ i φ == evalBool σ i ψ
  | .next φ =>
      if h : i.val + 1 < σ.length then evalBool σ ⟨i.val + 1, h⟩ φ else false
  | .globally φ =>
      (List.finRange σ.length).all fun j ↦ !decide (i ≤ j) || evalBool σ j φ
  | .eventually φ =>
      (List.finRange σ.length).any fun j ↦ decide (i ≤ j) && evalBool σ j φ
  | .until φ ψ =>
      (List.finRange σ.length).any fun j ↦
        decide (i ≤ j) && evalBool σ j ψ &&
          (List.finRange σ.length).all fun k ↦
            !(decide (i ≤ k) && decide (k < j)) || evalBool σ k φ
  | .previous φ =>
      if _ : 0 < i.val then
        evalBool σ ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ φ
      else false
  | .historically φ =>
      (List.finRange σ.length).all fun j ↦ !decide (j ≤ i) || evalBool σ j φ
  | .once φ =>
      (List.finRange σ.length).any fun j ↦ decide (j ≤ i) && evalBool σ j φ
  | .since φ ψ =>
      (List.finRange σ.length).any fun j ↦
        decide (j ≤ i) && evalBool σ j ψ &&
          (List.finRange σ.length).all fun k ↦
            !(decide (j < k) && decide (k ≤ i)) || evalBool σ k φ

/-- Soundness and completeness of the syntax-tree evaluator `evalBool` with respect to
Definition 2's finite-trace satisfaction relation `Satisfies` (`main.tex:466, 472`). -/
theorem evalBool_eq_true_iff (σ : BoolTrace AP) (i : Fin σ.length) (φ : Formula AP) :
    evalBool σ i φ = true ↔ Satisfies σ.toFiniteTrace (σ.toFiniteTraceIdx i) φ := by
  induction φ generalizing i with
  | atom p =>
    simp [evalBool]
  | neg φ ih =>
    simp only [evalBool, Bool.not_eq_true', satisfies_neg, ← ih]
    cases evalBool σ i φ <;> simp
  | conj φ ψ ih1 ih2 =>
    simp only [evalBool, Bool.and_eq_true, satisfies_conj, ih1, ih2]
  | disj φ ψ ih1 ih2 =>
    simp only [evalBool, Bool.or_eq_true, satisfies_disj, ih1, ih2]
  | iff φ ψ ih1 ih2 =>
    simp only [evalBool, beq_iff_eq, satisfies_iff, ← ih1, ← ih2]
    cases evalBool σ i φ <;> cases evalBool σ i ψ <;> simp
  | next φ ih =>
    simp only [evalBool, satisfies_next, BoolTrace.toFiniteTraceIdx_val,
      BoolTrace.length_toFiniteTrace]
    by_cases h : i.val + 1 < σ.length
    · simp only [h, ↓reduceDIte, exists_true_left, ih ⟨i.val + 1, h⟩]
      rfl
    · simp [h]
  | globally φ ih =>
    simp only [evalBool, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, satisfies_globally]
    constructor
    · intro h j hij
      let j' : Fin σ.length := j.cast (BoolTrace.length_toFiniteTrace σ)
      have hj' : σ.toFiniteTraceIdx j' = j := Fin.ext rfl
      rw [← hj', ← ih j']
      have hij' : i ≤ j' := hij
      rcases h j' with hnot | htrue
      · exact (hnot hij').elim
      · exact htrue
    · intro h j
      by_cases hij : i ≤ j
      · exact Or.inr ((ih j).mpr (h (σ.toFiniteTraceIdx j) hij))
      · exact Or.inl hij
  | eventually φ ih =>
    simp only [evalBool, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      decide_eq_true_eq, satisfies_eventually]
    constructor
    · rintro ⟨j, hij, hsat⟩
      exact ⟨σ.toFiniteTraceIdx j, hij, (ih j).mp hsat⟩
    · rintro ⟨j, hij, hsat⟩
      let j' : Fin σ.length := j.cast (BoolTrace.length_toFiniteTrace σ)
      have hj' : σ.toFiniteTraceIdx j' = j := Fin.ext rfl
      rw [← hj'] at hsat
      exact ⟨j', hij, (ih j').mpr hsat⟩
  | «until» φ ψ ih1 ih2 =>
    simp only [evalBool, List.any_eq_true, List.all_eq_true, List.mem_finRange, true_and,
      true_implies, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, satisfies_until]
    constructor
    · rintro ⟨j, ⟨hij, hψ⟩, hφ⟩
      refine ⟨σ.toFiniteTraceIdx j, hij, (ih2 j).mp hψ, fun k hik hkj ↦ ?_⟩
      let k' : Fin σ.length := k.cast (BoolTrace.length_toFiniteTrace σ)
      have hk' : σ.toFiniteTraceIdx k' = k := Fin.ext rfl
      rw [← hk', ← ih1 k']
      rcases hφ k' with (h1 | h2) | htrue
      · exact (h1 hik).elim
      · exact (h2 hkj).elim
      · exact htrue
    · rintro ⟨j, hij, hψ, hφ⟩
      let j' : Fin σ.length := j.cast (BoolTrace.length_toFiniteTrace σ)
      have hj' : σ.toFiniteTraceIdx j' = j := Fin.ext rfl
      rw [← hj'] at hψ
      refine ⟨j', ⟨hij, (ih2 j').mpr hψ⟩, fun k ↦ ?_⟩
      by_cases hik : i ≤ k
      · by_cases hkj : k < j'
        · refine Or.inr ((ih1 k).mpr (hφ (σ.toFiniteTraceIdx k) hik ?_))
          rw [← hj']
          exact hkj
        · exact Or.inl (Or.inr hkj)
      · exact Or.inl (Or.inl hik)
  | previous φ ih =>
    simp only [evalBool, satisfies_previous, BoolTrace.toFiniteTraceIdx_val]
    by_cases h : 0 < i.val
    · simp only [h, ↓reduceDIte, exists_true_left,
        ih ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩]
      rfl
    · simp [h]
  | historically φ ih =>
    simp only [evalBool, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, satisfies_historically]
    constructor
    · intro h j hji
      let j' : Fin σ.length := j.cast (BoolTrace.length_toFiniteTrace σ)
      have hj' : σ.toFiniteTraceIdx j' = j := Fin.ext rfl
      rw [← hj', ← ih j']
      rcases h j' with hnot | htrue
      · exact (hnot hji).elim
      · exact htrue
    · intro h j
      by_cases hji : j ≤ i
      · exact Or.inr ((ih j).mpr (h (σ.toFiniteTraceIdx j) hji))
      · exact Or.inl hji
  | once φ ih =>
    simp only [evalBool, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      decide_eq_true_eq, satisfies_once]
    constructor
    · rintro ⟨j, hji, hsat⟩
      exact ⟨σ.toFiniteTraceIdx j, hji, (ih j).mp hsat⟩
    · rintro ⟨j, hji, hsat⟩
      let j' : Fin σ.length := j.cast (BoolTrace.length_toFiniteTrace σ)
      have hj' : σ.toFiniteTraceIdx j' = j := Fin.ext rfl
      rw [← hj'] at hsat
      exact ⟨j', hji, (ih j').mpr hsat⟩
  | since φ ψ ih1 ih2 =>
    simp only [evalBool, List.any_eq_true, List.all_eq_true, List.mem_finRange, true_and,
      true_implies, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, satisfies_since]
    constructor
    · rintro ⟨j, ⟨hji, hψ⟩, hφ⟩
      refine ⟨σ.toFiniteTraceIdx j, hji, (ih2 j).mp hψ, fun k hjk hki ↦ ?_⟩
      let k' : Fin σ.length := k.cast (BoolTrace.length_toFiniteTrace σ)
      have hk' : σ.toFiniteTraceIdx k' = k := Fin.ext rfl
      rw [← hk', ← ih1 k']
      rcases hφ k' with (h1 | h2) | htrue
      · exact (h1 hjk).elim
      · exact (h2 hki).elim
      · exact htrue
    · rintro ⟨j, hji, hψ, hφ⟩
      let j' : Fin σ.length := j.cast (BoolTrace.length_toFiniteTrace σ)
      have hj' : σ.toFiniteTraceIdx j' = j := Fin.ext rfl
      rw [← hj'] at hψ
      refine ⟨j', ⟨hji, (ih2 j').mpr hψ⟩, fun k ↦ ?_⟩
      by_cases hjk : j' < k
      · by_cases hki : k ≤ i
        · refine Or.inr ((ih1 k).mpr (hφ (σ.toFiniteTraceIdx k) ?_ hki))
          rw [← hj']
          exact hjk
        · exact Or.inl (Or.inr hki)
      · exact Or.inl (Or.inl hjk)

/-- Computable decidability of finite-trace `PLTL` satisfaction on any `BoolTrace`. -/
def decidableSatisfiesOfBoolTrace (σ : BoolTrace AP) (i : Fin σ.length) (φ : Formula AP) :
    Decidable (Satisfies σ.toFiniteTrace (σ.toFiniteTraceIdx i) φ) :=
  decidable_of_iff (evalBool σ i φ = true) (evalBool_eq_true_iff σ i φ)

end ASTEvaluator

section CslibBTLBridge

open Cslib.Logic
open Cslib.Logic.Modal
open scoped Cslib.Logic.InferenceSystem Cslib.Logic.Modal.BTL

variable {AP : Type u}

/-- Interpret a finite trace `σ` as an upstream `Cslib.Logic.Modal.BTL.Model` whose worlds are
positions `Fin σ.length` ordered by `≤` (reflexive future/past accessibility). -/
def FiniteTrace.toBTLModel (σ : FiniteTrace AP) : BTL.Model (Fin σ.length) AP where
  r := fun i j ↦ i ≤ j
  v := fun i p ↦ p ∈ σ.state i

/-- Translate any formula in the `{□, ◇, □⁻¹, ◇⁻¹}` fragment of `PLTL` into an upstream
`Cslib.Logic.Modal.BTL.Proposition`. -/
def Formula.toBTL : (φ : Formula AP) → φ.IsBTL → BTL.Proposition AP
  | .atom p, _ => .atom p
  | .neg φ, h => HasNot.not (φ.toBTL (by cases h with | neg h' => exact h'))
  | .conj φ ψ, h =>
      HasAnd.and
        (φ.toBTL (by cases h with | conj h1 _ => exact h1))
        (ψ.toBTL (by cases h with | conj _ h2 => exact h2))
  | .disj φ ψ, h =>
      HasOr.or
        (φ.toBTL (by cases h with | disj h1 _ => exact h1))
        (ψ.toBTL (by cases h with | disj _ h2 => exact h2))
  | .iff φ ψ, h =>
      HasIff.iff
        (φ.toBTL (by cases h with | iff h1 _ => exact h1))
        (ψ.toBTL (by cases h with | iff _ h2 => exact h2))
  | .globally φ, h =>
      HasDynamicBox.dynBox BTL.Direction.F
        (φ.toBTL (by cases h with | globally h' => exact h'))
  | .eventually φ, h =>
      HasDynamicDiamond.dynDiamond BTL.Direction.F
        (φ.toBTL (by cases h with | eventually h' => exact h'))
  | .historically φ, h =>
      HasDynamicBox.dynBox BTL.Direction.P
        (φ.toBTL (by cases h with | historically h' => exact h'))
  | .once φ, h =>
      HasDynamicDiamond.dynDiamond BTL.Direction.P
        (φ.toBTL (by cases h with | once h' => exact h'))
  | .next _, h => nomatch h
  | .until _ _, h => nomatch h
  | .previous _, h => nomatch h
  | .since _ _, h => nomatch h

/-- On the BTL fragment, finite-trace `PLTL` satisfaction coincides exactly with upstream
`Cslib.Logic.Modal.BTL` satisfaction on `σ.toBTLModel`. -/
theorem satisfies_iff_btl (σ : FiniteTrace AP) (i : Fin σ.length) (φ : Formula AP)
    (h : φ.IsBTL) :
    Satisfies σ i φ ↔ ⇓BTL[σ.toBTLModel, i ⊨ φ.toBTL h] := by
  induction φ generalizing i with
  | atom p =>
    rw [satisfies_atom, Formula.toBTL, Satisfies.btl_atom_iff]
    rfl
  | neg φ ih =>
    cases h with
    | neg h' =>
      simpa [Formula.toBTL, Satisfies.not_iff_not] using (ih i h').not
  | conj φ ψ ih1 ih2 =>
    cases h with
    | conj h1 h2 =>
      rw [satisfies_conj, Formula.toBTL, Satisfies.and_iff_and, ih1 i h1, ih2 i h2]
  | disj φ ψ ih1 ih2 =>
    cases h with
    | disj h1 h2 =>
      rw [satisfies_disj, Formula.toBTL, Satisfies.or_iff_or, ih1 i h1, ih2 i h2]
  | iff φ ψ ih1 ih2 =>
    cases h with
    | iff h1 h2 =>
      rw [satisfies_iff, Formula.toBTL, Satisfies.iff_iff_iff, ih1 i h1, ih2 i h2]
  | globally φ ih =>
    cases h with
    | globally h' =>
      rw [satisfies_globally, Formula.toBTL, Satisfies.btl_future_always_iff]
      exact forall_congr' fun j ↦ imp_congr_right fun _ ↦ ih j h'
  | eventually φ ih =>
    cases h with
    | eventually h' =>
      rw [satisfies_eventually, Formula.toBTL, Satisfies.btl_future_sometime_iff]
      exact exists_congr fun j ↦ and_congr_right fun _ ↦ ih j h'
  | historically φ ih =>
    cases h with
    | historically h' =>
      rw [satisfies_historically, Formula.toBTL, Satisfies.btl_past_always_iff]
      exact forall_congr' fun j ↦ imp_congr_right fun _ ↦ ih j h'
  | once φ ih =>
    cases h with
    | once h' =>
      rw [satisfies_once, Formula.toBTL, Satisfies.btl_past_sometime_iff]
      exact exists_congr fun j ↦ and_congr_right fun _ ↦ ih j h'
  | next _ => nomatch h
  | «until» _ _ => nomatch h
  | previous _ => nomatch h
  | since _ _ => nomatch h

end CslibBTLBridge

end Papers.arxiv_2607_05062
