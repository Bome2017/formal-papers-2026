module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jensen Bridges and Michael Waite, "A Bijective Proof of an Unbalanced Wilf-Equivalence",
arXiv:2608.21684v2 (submitted 2026-10-06, updated 2026-10-08),
https://arxiv.org/abs/2608.21684v2. Original paper copyright (c) 2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.PermutationPattern.TopStatistics

/-!
# Preliminaries and Pattern Classes for `arXiv:2608.21684v2`

Foundational objects and lemmas in `namespace Papers.arxiv_2608_21684` for Jensen Bridges and
Michael Waite's paper *A Bijective Proof of an Unbalanced Wilf-Equivalence* (`arXiv:2608.21684v2`,
`main_3_.tex`).

## Main declarations

- **Canonical patterns**: `perm4231`, `perm4321`, `perm45321`, `perm54312`, their index-inequality
  containment and avoidance characterizations on `PatternPerm` and `Equiv.Perm (Fin n)`, and
  monotone inclusions from `4321` into `45321` and `54312`.
- **Pattern-set avoidance and unbalanced Wilf-equivalence** (Section 1):
  `AvoidsPatternSet`, `avoidsSetFinset`, `IsSetWilfEquivalent`, `IsUnbalancedWilfEquivalent`,
  `sourcePatternSet`, and `targetPatternSet`.
- **Lexicographic order and paper examples** (Section 2, Definition 2.1, Example 2.2,
  Definition 2.3, Example 2.4): `IsLexLeft`, `IsLexRight`, `PairLexLt`, `PairLexLe`,
  `IsLexLt`, `example2_2`, and `example2_4`.
- **Non-terminal `54312` invariant**: `NoTerminal54312` (every `54312` pattern is followed by an
  entry smaller than its `1`-entry) and its bridge lemmas showing that avoiding `54312` or `4321`
  implies `NoTerminal54312`, while `NoTerminal54312` together with avoiding `4231` (or `4321`)
  yields full `54312`-avoidance.

## Source correspondence

- `main_3_.tex`, Sections 1–2:
  - Section 1 (`Introduction`): `AvoidsPatternSet`, `avoidsSetFinset`, `IsSetWilfEquivalent`,
    `IsUnbalancedWilfEquivalent`, `sourcePatternSet`, `targetPatternSet`.
  - Section 2, Definition 2.1 (`Preliminaries`): delegated to `Equiv.Perm.ContainsPattern` and
    `Equiv.Perm.AvoidsPattern` (`PaperLib.Combinatorics.PermutationPattern.SmallPatterns`).
  - Section 2, Example 2.2: `example2_2`.
  - Section 2, Definition 2.3: `IsLexLeft`, `IsLexRight`.
  - Section 2, Example 2.4: `example2_4`.
-/

public section

namespace Papers.arxiv_2608_21684

open Equiv (Perm)

private lemma not_exists_quad {α : Type*} [LT α] {P : α → α → α → α → Prop} :
    (¬ ∃ i j k l : α, i < j ∧ j < k ∧ k < l ∧ P i j k l) ↔
      ∀ i j k l : α, i < j → j < k → k < l → ¬ P i j k l :=
  ⟨fun h i j k l hij hjk hkl hp ↦ h ⟨i, j, k, l, hij, hjk, hkl, hp⟩,
   fun h ⟨i, j, k, l, hij, hjk, hkl, hp⟩ ↦ h i j k l hij hjk hkl hp⟩

private lemma not_exists_five {α : Type*} [LT α] {P : α → α → α → α → α → Prop} :
    (¬ ∃ a b c d e : α, a < b ∧ b < c ∧ c < d ∧ d < e ∧ P a b c d e) ↔
      ∀ a b c d e : α, a < b → b < c → c < d → d < e → ¬ P a b c d e :=
  ⟨fun h a b c d e hab hbc hcd hde hp ↦ h ⟨a, b, c, d, e, hab, hbc, hcd, hde, hp⟩,
   fun h ⟨a, b, c, d, e, hab, hbc, hcd, hde, hp⟩ ↦ h a b c d e hab hbc hcd hde hp⟩

private lemma strictMono_fin4_iff {α : Type*} [Preorder α] (f : Fin 4 → α) :
    StrictMono f ↔ f 0 < f 1 ∧ f 1 < f 2 ∧ f 2 < f 3 := by
  rw [Fin.strictMono_iff_lt_succ]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma strictMono_fin5_iff {α : Type*} [Preorder α] (f : Fin 5 → α) :
    StrictMono f ↔ f 0 < f 1 ∧ f 1 < f 2 ∧ f 2 < f 3 ∧ f 3 < f 4 := by
  rw [Fin.strictMono_iff_lt_succ]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private def pos4 {α : Type*} (i j k l : α) : Fin 4 → α
  | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k | ⟨3, _⟩ => l

private def pos5 {α : Type*} (a b c d e : α) : Fin 5 → α
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d | ⟨4, _⟩ => e

/-! ### 1. Canonical patterns `4231`, `4321`, `45321`, `54312` -/

section CanonicalPaperPatterns

open PatternPerm

/-- The permutation `4231` of size `4` (`0 ↦ 3, 1 ↦ 1, 2 ↦ 2, 3 ↦ 0`). -/
@[expose] def perm4231 : PatternPerm := ofList [4, 2, 3, 1] (by decide) (by decide) (by decide)

/-- The decreasing permutation `4321` of size `4` (`0 ↦ 3, 1 ↦ 2, 2 ↦ 1, 3 ↦ 0`). -/
@[expose] def perm4321 : PatternPerm := decreasingPerm 4 (by decide)

/-- The permutation `45321` of size `5` (`0 ↦ 3, 1 ↦ 4, 2 ↦ 2, 3 ↦ 1, 4 ↦ 0`). -/
@[expose] def perm45321 : PatternPerm := ofList [4, 5, 3, 2, 1] (by decide) (by decide) (by decide)

/-- The permutation `54312` of size `5` (`0 ↦ 4, 1 ↦ 3, 2 ↦ 2, 3 ↦ 0, 4 ↦ 1`). -/
@[expose] def perm54312 : PatternPerm := ofList [5, 4, 3, 1, 2] (by decide) (by decide) (by decide)

@[simp, grind =] theorem size_perm4231 : perm4231.size = 4 := rfl
@[simp, grind =] theorem size_perm4321 : perm4321.size = 4 := rfl
@[simp, grind =] theorem size_perm45321 : perm45321.size = 5 := rfl
@[simp, grind =] theorem size_perm54312 : perm54312.size = 5 := rfl

/-- `perm4321` agrees with the one-line list `[4, 3, 2, 1]`. -/
theorem perm4321_eq_ofList :
    perm4321 = ofList [4, 3, 2, 1] (by decide) (by decide) (by decide) := by decide

/-- Entry values of the pattern `perm4231`. -/
theorem val_perm_perm4231 (i : Fin 4) :
    (perm4231.perm i).val = ([3, 1, 2, 0] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- Entry values of the pattern `perm4321`. -/
theorem val_perm_perm4321 (i : Fin 4) :
    (perm4321.perm i).val = ([3, 2, 1, 0] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- Entry values of the pattern `perm45321`. -/
theorem val_perm_perm45321 (i : Fin 5) :
    (perm45321.perm i).val = ([3, 4, 2, 1, 0] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- Entry values of the pattern `perm54312`. -/
theorem val_perm_perm54312 (i : Fin 5) :
    (perm54312.perm i).val = ([4, 3, 2, 0, 1] : List ℕ)[i.val] := by fin_cases i <;> rfl

private lemma isOrderIsomorphic_iff_strictMono_comp_symm {σ π : PatternPerm}
    (pos : Fin σ.size → Fin π.size) :
    IsOrderIsomorphic (fun t ↦ π.perm (pos t)) σ.perm ↔
      StrictMono (fun x : Fin σ.size ↦ π.perm (pos (σ.perm.symm x))) := by
  rw [isOrderIsomorphic_def]
  refine ⟨fun h x y hxy ↦ (h (σ.perm.symm x) (σ.perm.symm y)).mpr ?_, fun hsm a b ↦ ?_⟩
  · simpa only [Equiv.apply_symm_apply] using hxy
  · simpa only [Equiv.symm_apply_apply] using hsm.lt_iff_lt (a := σ.perm a) (b := σ.perm b)

private lemma le_iff_quad {σ π : PatternPerm} (hsz : σ.size = 4) (a b c d : Fin 4)
    (ha : (σ.perm (a.cast hsz.symm)).val = 0)
    (hb : (σ.perm (b.cast hsz.symm)).val = 1)
    (hc : (σ.perm (c.cast hsz.symm)).val = 2)
    (hd : (σ.perm (d.cast hsz.symm)).val = 3) :
    σ ≤ π ↔
      ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
        π.perm (pos4 i j k l a) < π.perm (pos4 i j k l b) ∧
        π.perm (pos4 i j k l b) < π.perm (pos4 i j k l c) ∧
        π.perm (pos4 i j k l c) < π.perm (pos4 i j k l d) := by
  cases σ with
  | mk m hm p =>
    dsimp only at hsz ha hb hc hd; subst hsz
    have ha' : p a = 0 := Fin.ext ha; have hb' : p b = 1 := Fin.ext hb
    have hc' : p c = 2 := Fin.ext hc; have hd' : p d = 3 := Fin.ext hd
    have h0 : p.symm 0 = a := (Equiv.symm_apply_eq p).mpr ha'.symm
    have h1 : p.symm 1 = b := (Equiv.symm_apply_eq p).mpr hb'.symm
    have h2 : p.symm 2 = c := (Equiv.symm_apply_eq p).mpr hc'.symm
    have h3 : p.symm 3 = d := (Equiv.symm_apply_eq p).mpr hd'.symm
    rw [le_iff_nonempty_embedding]
    constructor
    · rintro ⟨f⟩
      have hpos : ∀ t : Fin 4, pos4 (f 0) (f 1) (f 2) (f 3) t = f t := fun t ↦ by
        fin_cases t <;> rfl
      refine ⟨f 0, f 1, f 2, f 3, f.strictMono (by decide : (0 : Fin 4) < 1),
        f.strictMono (by decide : (1 : Fin 4) < 2), f.strictMono (by decide : (2 : Fin 4) < 3),
        ?_, ?_, ?_⟩
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p a < p b; rw [ha', hb']; decide
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p b < p c; rw [hb', hc']; decide
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p c < p d; rw [hc', hd']; decide
    · rintro ⟨i, j, k, l, hij, hjk, hkl, hab, hbc, hcd⟩
      refine ⟨⟨OrderEmbedding.ofStrictMono (pos4 i j k l)
          ((strictMono_fin4_iff (pos4 i j k l)).mpr ⟨hij, hjk, hkl⟩),
        (isOrderIsomorphic_iff_strictMono_comp_symm (σ := ⟨4, hm, p⟩) (pos4 i j k l)).mpr ?_⟩⟩
      exact (strictMono_fin4_iff _).mpr
        ⟨by simpa [h0, h1] using hab, by simpa [h1, h2] using hbc, by simpa [h2, h3] using hcd⟩

private lemma le_iff_five {σ π : PatternPerm} (hsz : σ.size = 5) (a b c d e : Fin 5)
    (ha : (σ.perm (a.cast hsz.symm)).val = 0)
    (hb : (σ.perm (b.cast hsz.symm)).val = 1)
    (hc : (σ.perm (c.cast hsz.symm)).val = 2)
    (hd : (σ.perm (d.cast hsz.symm)).val = 3)
    (he : (σ.perm (e.cast hsz.symm)).val = 4) :
    σ ≤ π ↔
      ∃ i j k l m : Fin π.size, i < j ∧ j < k ∧ k < l ∧ l < m ∧
        π.perm (pos5 i j k l m a) < π.perm (pos5 i j k l m b) ∧
        π.perm (pos5 i j k l m b) < π.perm (pos5 i j k l m c) ∧
        π.perm (pos5 i j k l m c) < π.perm (pos5 i j k l m d) ∧
        π.perm (pos5 i j k l m d) < π.perm (pos5 i j k l m e) := by
  cases σ with
  | mk n hn p =>
    dsimp only at hsz ha hb hc hd he; subst hsz
    have ha' : p a = 0 := Fin.ext ha; have hb' : p b = 1 := Fin.ext hb
    have hc' : p c = 2 := Fin.ext hc; have hd' : p d = 3 := Fin.ext hd
    have he' : p e = 4 := Fin.ext he
    have h0 : p.symm 0 = a := (Equiv.symm_apply_eq p).mpr ha'.symm
    have h1 : p.symm 1 = b := (Equiv.symm_apply_eq p).mpr hb'.symm
    have h2 : p.symm 2 = c := (Equiv.symm_apply_eq p).mpr hc'.symm
    have h3 : p.symm 3 = d := (Equiv.symm_apply_eq p).mpr hd'.symm
    have h4 : p.symm 4 = e := (Equiv.symm_apply_eq p).mpr he'.symm
    rw [le_iff_nonempty_embedding]
    constructor
    · rintro ⟨f⟩
      have hpos : ∀ t : Fin 5, pos5 (f 0) (f 1) (f 2) (f 3) (f 4) t = f t := fun t ↦ by
        fin_cases t <;> rfl
      refine ⟨f 0, f 1, f 2, f 3, f 4, f.strictMono (by decide : (0 : Fin 5) < 1),
        f.strictMono (by decide : (1 : Fin 5) < 2), f.strictMono (by decide : (2 : Fin 5) < 3),
        f.strictMono (by decide : (3 : Fin 5) < 4), ?_, ?_, ?_, ?_⟩
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p a < p b; rw [ha', hb']; decide
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p b < p c; rw [hb', hc']; decide
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p c < p d; rw [hc', hd']; decide
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p d < p e; rw [hd', he']; decide
    · rintro ⟨i, j, k, l, m, hij, hjk, hkl, hlm, hab, hbc, hcd, hde⟩
      refine ⟨⟨OrderEmbedding.ofStrictMono (pos5 i j k l m)
          ((strictMono_fin5_iff (pos5 i j k l m)).mpr ⟨hij, hjk, hkl, hlm⟩),
        (isOrderIsomorphic_iff_strictMono_comp_symm
          (σ := ⟨5, hn, p⟩) (pos5 i j k l m)).mpr ?_⟩⟩
      exact (strictMono_fin5_iff _).mpr ⟨by simpa [h0, h1] using hab,
        by simpa [h1, h2] using hbc, by simpa [h2, h3] using hcd, by simpa [h3, h4] using hde⟩

/-- `4231` is contained in `π` iff there exist `i < j < k < l` with
`π(l) < π(j) < π(k) < π(i)`. -/
theorem perm4231_le_iff (π : PatternPerm) :
    perm4231 ≤ π ↔
      ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
        π.perm l < π.perm j ∧ π.perm j < π.perm k ∧ π.perm k < π.perm i :=
  le_iff_quad size_perm4231 3 1 2 0 rfl rfl rfl rfl

/-- `π` avoids `4231` iff no quadruple `i < j < k < l` satisfies
`π(l) < π(j) < π(k) < π(i)`. -/
theorem avoids_perm4231_iff (π : PatternPerm) :
    π.Avoids perm4231 ↔
      ∀ i j k l : Fin π.size, i < j → j < k → k < l →
        ¬ (π.perm l < π.perm j ∧ π.perm j < π.perm k ∧ π.perm k < π.perm i) :=
  (avoids_iff.trans (perm4231_le_iff π).not).trans not_exists_quad

/-- `4321` is contained in `π` iff there exist `i < j < k < l` with
`π(l) < π(k) < π(j) < π(i)`. -/
theorem perm4321_le_iff (π : PatternPerm) :
    perm4321 ≤ π ↔
      ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
        π.perm l < π.perm k ∧ π.perm k < π.perm j ∧ π.perm j < π.perm i :=
  le_iff_quad size_perm4321 3 2 1 0 rfl rfl rfl rfl

/-- `π` avoids `4321` iff no quadruple `i < j < k < l` satisfies
`π(l) < π(k) < π(j) < π(i)`. -/
theorem avoids_perm4321_iff (π : PatternPerm) :
    π.Avoids perm4321 ↔
      ∀ i j k l : Fin π.size, i < j → j < k → k < l →
        ¬ (π.perm l < π.perm k ∧ π.perm k < π.perm j ∧ π.perm j < π.perm i) :=
  (avoids_iff.trans (perm4321_le_iff π).not).trans not_exists_quad

/-- `45321` is contained in `π` iff there exist `i < j < k < l < m` with
`π(m) < π(l) < π(k) < π(i) < π(j)`. -/
theorem perm45321_le_iff (π : PatternPerm) :
    perm45321 ≤ π ↔
      ∃ i j k l m : Fin π.size, i < j ∧ j < k ∧ k < l ∧ l < m ∧
        π.perm m < π.perm l ∧ π.perm l < π.perm k ∧ π.perm k < π.perm i ∧
        π.perm i < π.perm j :=
  le_iff_five size_perm45321 4 3 2 0 1 rfl rfl rfl rfl rfl

/-- `π` avoids `45321` iff no quintuple `i < j < k < l < m` satisfies
`π(m) < π(l) < π(k) < π(i) < π(j)`. -/
theorem avoids_perm45321_iff (π : PatternPerm) :
    π.Avoids perm45321 ↔
      ∀ i j k l m : Fin π.size, i < j → j < k → k < l → l < m →
        ¬ (π.perm m < π.perm l ∧ π.perm l < π.perm k ∧ π.perm k < π.perm i ∧
          π.perm i < π.perm j) :=
  (avoids_iff.trans (perm45321_le_iff π).not).trans not_exists_five

/-- `54312` is contained in `π` iff there exist `i < j < k < l < m` with
`π(l) < π(m) < π(k) < π(j) < π(i)`. -/
theorem perm54312_le_iff (π : PatternPerm) :
    perm54312 ≤ π ↔
      ∃ i j k l m : Fin π.size, i < j ∧ j < k ∧ k < l ∧ l < m ∧
        π.perm l < π.perm m ∧ π.perm m < π.perm k ∧ π.perm k < π.perm j ∧
        π.perm j < π.perm i :=
  le_iff_five size_perm54312 3 4 2 1 0 rfl rfl rfl rfl rfl

/-- `π` avoids `54312` iff no quintuple `i < j < k < l < m` satisfies
`π(l) < π(m) < π(k) < π(j) < π(i)`. -/
theorem avoids_perm54312_iff (π : PatternPerm) :
    π.Avoids perm54312 ↔
      ∀ i j k l m : Fin π.size, i < j → j < k → k < l → l < m →
        ¬ (π.perm l < π.perm m ∧ π.perm m < π.perm k ∧ π.perm k < π.perm j ∧
          π.perm j < π.perm i) :=
  (avoids_iff.trans (perm54312_le_iff π).not).trans not_exists_five

/-- `4321` embeds into `45321` (via entries `4, 3, 2, 1`). -/
theorem perm4321_le_perm45321 : perm4321 ≤ perm45321 := by decide

/-- `4321` embeds into `54312` (via entries `5, 4, 3, 1`). -/
theorem perm4321_le_perm54312 : perm4321 ≤ perm54312 := by decide

end CanonicalPaperPatterns

section PermIndexCharacterizations

open Equiv.Perm

private lemma containsPattern_lift_exists {n : ℕ} {ω : Perm (Fin n)} {π : PatternPerm}
    {P : Fin n → Prop} (hpos : ∀ hn : 0 < n, π ≤ PatternPerm.ofPerm hn ω ↔ ∃ i, P i) :
    ω.ContainsPattern π ↔ ∃ i, P i := by
  by_cases hn : 0 < n
  · rw [containsPattern_iff_le_ofPerm hn, hpos hn]
  · exact ⟨fun ⟨h, _⟩ ↦ absurd h hn, fun ⟨i, _⟩ ↦ absurd ((Nat.zero_le _).trans_lt i.isLt) hn⟩

/-- `ω : Perm (Fin n)` contains `4231` iff there exist `i < j < k < l` with
`ω l < ω j < ω k < ω i`. -/
theorem containsPattern_perm4231_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm4231 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω l < ω j ∧ ω j < ω k ∧ ω k < ω i :=
  containsPattern_lift_exists fun hn ↦ perm4231_le_iff (PatternPerm.ofPerm hn ω)

/-- `ω : Perm (Fin n)` avoids `4231` iff no quadruple `i < j < k < l` satisfies
`ω l < ω j < ω k < ω i`. -/
theorem avoidsPattern_perm4231_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm4231 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω l < ω j ∧ ω j < ω k ∧ ω k < ω i) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm4231_iff ω).not.trans not_exists_quad)

/-- `ω : Perm (Fin n)` contains `4321` iff there exist `i < j < k < l` with
`ω l < ω k < ω j < ω i`. -/
theorem containsPattern_perm4321_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm4321 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω l < ω k ∧ ω k < ω j ∧ ω j < ω i :=
  containsPattern_lift_exists fun hn ↦ perm4321_le_iff (PatternPerm.ofPerm hn ω)

/-- `ω : Perm (Fin n)` avoids `4321` iff no quadruple `i < j < k < l` satisfies
`ω l < ω k < ω j < ω i`. -/
theorem avoidsPattern_perm4321_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm4321 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω l < ω k ∧ ω k < ω j ∧ ω j < ω i) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm4321_iff ω).not.trans not_exists_quad)

/-- `ω : Perm (Fin n)` contains `45321` iff there exist `i < j < k < l < m` with
`ω m < ω l < ω k < ω i < ω j`. -/
theorem containsPattern_perm45321_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm45321 ↔
      ∃ i j k l m : Fin n, i < j ∧ j < k ∧ k < l ∧ l < m ∧
        ω m < ω l ∧ ω l < ω k ∧ ω k < ω i ∧ ω i < ω j :=
  containsPattern_lift_exists fun hn ↦ perm45321_le_iff (PatternPerm.ofPerm hn ω)

/-- `ω : Perm (Fin n)` avoids `45321` iff no quintuple `i < j < k < l < m` satisfies
`ω m < ω l < ω k < ω i < ω j`. -/
theorem avoidsPattern_perm45321_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm45321 ↔
      ∀ i j k l m : Fin n, i < j → j < k → k < l → l < m →
        ¬ (ω m < ω l ∧ ω l < ω k ∧ ω k < ω i ∧ ω i < ω j) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm45321_iff ω).not.trans not_exists_five)

/-- `ω : Perm (Fin n)` contains `54312` iff there exist `i < j < k < l < m` with
`ω l < ω m < ω k < ω j < ω i`. -/
theorem containsPattern_perm54312_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm54312 ↔
      ∃ i j k l m : Fin n, i < j ∧ j < k ∧ k < l ∧ l < m ∧
        ω l < ω m ∧ ω m < ω k ∧ ω k < ω j ∧ ω j < ω i :=
  containsPattern_lift_exists fun hn ↦ perm54312_le_iff (PatternPerm.ofPerm hn ω)

/-- `ω : Perm (Fin n)` avoids `54312` iff no quintuple `i < j < k < l < m` satisfies
`ω l < ω m < ω k < ω j < ω i`. -/
theorem avoidsPattern_perm54312_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm54312 ↔
      ∀ i j k l m : Fin n, i < j → j < k → k < l → l < m →
        ¬ (ω l < ω m ∧ ω m < ω k ∧ ω k < ω j ∧ ω j < ω i) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm54312_iff ω).not.trans not_exists_five)

/-- Any `4321`-avoiding permutation also avoids `45321`. -/
theorem avoidsPattern_perm45321_of_avoids_perm4321 {n : ℕ} {ω : Perm (Fin n)}
    (h : ω.AvoidsPattern perm4321) : ω.AvoidsPattern perm45321 :=
  h.mono_right perm4321_le_perm45321

/-- Any `4321`-avoiding permutation also avoids `54312`. -/
theorem avoidsPattern_perm54312_of_avoids_perm4321 {n : ℕ} {ω : Perm (Fin n)}
    (h : ω.AvoidsPattern perm4321) : ω.AvoidsPattern perm54312 :=
  h.mono_right perm4321_le_perm54312

end PermIndexCharacterizations

/-! ### 2. Pattern-set avoidance `Av_n(S)` and Wilf-equivalence (Section 1) -/

section PatternSetAvoidance

/-- A permutation `ω : Perm (Fin n)` avoids a finite set of patterns `S` when it avoids every
pattern `π ∈ S`. -/
@[expose] def AvoidsPatternSet {n : ℕ} (ω : Perm (Fin n)) (S : Finset PatternPerm) : Prop :=
  ∀ π ∈ S, ω.AvoidsPattern π

theorem avoidsPatternSet_def {n : ℕ} (ω : Perm (Fin n)) (S : Finset PatternPerm) :
    AvoidsPatternSet ω S ↔ ∀ π ∈ S, ω.AvoidsPattern π := Iff.rfl

@[simp, grind =] theorem avoidsPatternSet_iff {n : ℕ} (ω : Perm (Fin n))
    (S : Finset PatternPerm) :
    AvoidsPatternSet ω S ↔ ∀ π ∈ S, ω.AvoidsPattern π := Iff.rfl

/-- Computable decidability of `AvoidsPatternSet`. -/
instance instDecidableAvoidsPatternSet {n : ℕ} (ω : Perm (Fin n)) (S : Finset PatternPerm) :
    Decidable (AvoidsPatternSet ω S) :=
  inferInstanceAs (Decidable (∀ π ∈ S, ω.AvoidsPattern π))

/-- The set `Av_n(S)` of permutations in `Perm (Fin n)` avoiding all patterns in `S`. -/
@[expose] def avoidsSetFinset (n : ℕ) (S : Finset PatternPerm) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun ω : Perm (Fin n) ↦ AvoidsPatternSet ω S

theorem avoidsSetFinset_def (n : ℕ) (S : Finset PatternPerm) :
    avoidsSetFinset n S = Finset.univ.filter fun ω : Perm (Fin n) ↦ AvoidsPatternSet ω S := rfl

@[simp, grind =] theorem mem_avoidsSetFinset {n : ℕ} {S : Finset PatternPerm}
    {ω : Perm (Fin n)} :
    ω ∈ avoidsSetFinset n S ↔ AvoidsPatternSet ω S := by
  simp [avoidsSetFinset_def]

/-- The cardinality of `Av_n(S)` equals the subtype cardinality of `{ω // AvoidsPatternSet ω S}`.
-/
theorem card_avoidsSetFinset_eq_card_subtype (n : ℕ) (S : Finset PatternPerm) :
    (avoidsSetFinset n S).card =
      Fintype.card {ω : Perm (Fin n) // AvoidsPatternSet ω S} := by
  rw [avoidsSetFinset_def, Fintype.card_subtype]

end PatternSetAvoidance

section SetWilfEquivalence

open PatternPerm

/-- Two finite pattern sets `S` and `S'` are Wilf-equivalent when `|Av_n(S)| = |Av_n(S')|` for
every `n : ℕ`. -/
@[expose] def IsSetWilfEquivalent (S S' : Finset PatternPerm) : Prop :=
  ∀ n : ℕ, (avoidsSetFinset n S).card = (avoidsSetFinset n S').card

theorem isSetWilfEquivalent_def (S S' : Finset PatternPerm) :
    IsSetWilfEquivalent S S' ↔
      ∀ n : ℕ, (avoidsSetFinset n S).card = (avoidsSetFinset n S').card :=
  Iff.rfl

/-- Two finite pattern sets `S` and `S'` have an unbalanced Wilf-equivalence when they are
Wilf-equivalent and have different cardinalities (`|S| ≠ |S'|`). -/
@[expose] def IsUnbalancedWilfEquivalent (S S' : Finset PatternPerm) : Prop :=
  IsSetWilfEquivalent S S' ∧ S.card ≠ S'.card

theorem isUnbalancedWilfEquivalent_def (S S' : Finset PatternPerm) :
    IsUnbalancedWilfEquivalent S S' ↔ IsSetWilfEquivalent S S' ∧ S.card ≠ S'.card := Iff.rfl

@[refl] theorem IsSetWilfEquivalent.refl (S : Finset PatternPerm) : IsSetWilfEquivalent S S :=
  fun _ ↦ rfl

@[symm] theorem IsSetWilfEquivalent.symm {S S' : Finset PatternPerm}
    (h : IsSetWilfEquivalent S S') : IsSetWilfEquivalent S' S := fun n ↦ (h n).symm

@[trans] theorem IsSetWilfEquivalent.trans {S₁ S₂ S₃ : Finset PatternPerm}
    (h₁ : IsSetWilfEquivalent S₁ S₂) (h₂ : IsSetWilfEquivalent S₂ S₃) :
    IsSetWilfEquivalent S₁ S₃ := fun n ↦ (h₁ n).trans (h₂ n)

/-- A family of bijections between `Av_n(S)` and `Av_n(S')` for all `n : ℕ` witnesses
pattern-set Wilf-equivalence. -/
theorem isSetWilfEquivalent_of_equiv {S S' : Finset PatternPerm}
    (e : ∀ n : ℕ,
      {ω : Perm (Fin n) // AvoidsPatternSet ω S} ≃
        {ω : Perm (Fin n) // AvoidsPatternSet ω S'}) :
    IsSetWilfEquivalent S S' := fun n ↦ by
  rw [card_avoidsSetFinset_eq_card_subtype, card_avoidsSetFinset_eq_card_subtype]
  exact Fintype.card_congr (e n)

/-- Singleton pattern-set Wilf-equivalence coincides with single-pattern `IsWilfEquivalent`. -/
theorem isSetWilfEquivalent_singleton_iff (σ τ : PatternPerm) :
    IsSetWilfEquivalent {σ} {τ} ↔ IsWilfEquivalent σ τ := by
  simp only [isSetWilfEquivalent_def, isWilfEquivalent_def, avoidsSetFinset_def,
    avoidsPatternSet_iff, Finset.mem_singleton, forall_eq]

/-- The source pattern basis `{3412, 4321}`. -/
@[expose] def sourcePatternSet : Finset PatternPerm := {perm3412, perm4321}

/-- The target pattern basis `{3412, 4231, 45321, 54312}`. -/
@[expose] def targetPatternSet : Finset PatternPerm := {perm3412, perm4231, perm45321, perm54312}

@[simp, grind =] theorem card_sourcePatternSet : sourcePatternSet.card = 2 := by decide
@[simp, grind =] theorem card_targetPatternSet : targetPatternSet.card = 4 := by decide

/-- Avoiding `sourcePatternSet` is avoiding `3412` and `4321`. -/
theorem avoidsPatternSet_sourcePatternSet_iff {n : ℕ}
    (ω : Perm (Fin n)) :
    AvoidsPatternSet ω sourcePatternSet ↔ ω.AvoidsPattern perm3412 ∧ ω.AvoidsPattern perm4321 := by
  simp [sourcePatternSet]

/-- Avoiding `targetPatternSet` is avoiding `3412`, `4231`, `45321`, and `54312`. -/
theorem avoidsPatternSet_targetPatternSet_iff {n : ℕ}
    (ω : Perm (Fin n)) :
    AvoidsPatternSet ω targetPatternSet ↔
      ω.AvoidsPattern perm3412 ∧ ω.AvoidsPattern perm4231 ∧
        ω.AvoidsPattern perm45321 ∧ ω.AvoidsPattern perm54312 := by
  simp [targetPatternSet]

end SetWilfEquivalence

/-! ### 3. Lexicographic order on index sequences and pairs (Definition 2.3) -/

section LexicographicOrder

/-- A length-`k` index tuple `idx₁ : Fin k → Fin n` is lexicographically left of `idx₂` when at
the first index `m` where they differ we have `idx₁ m < idx₂ m`. -/
@[expose] def IsLexLeft {k n : ℕ} (idx₁ idx₂ : Fin k → Fin n) : Prop :=
  ∃ m : Fin k, (∀ r : Fin k, r < m → idx₁ r = idx₂ r) ∧ idx₁ m < idx₂ m

/-- `idx₁` is lexicographically right of `idx₂` when `idx₂` is lexicographically left of `idx₁`.
-/
@[expose] def IsLexRight {k n : ℕ} (idx₁ idx₂ : Fin k → Fin n) : Prop :=
  IsLexLeft idx₂ idx₁

theorem isLexLeft_def {k n : ℕ} (idx₁ idx₂ : Fin k → Fin n) :
    IsLexLeft idx₁ idx₂ ↔
      ∃ m : Fin k, (∀ r : Fin k, r < m → idx₁ r = idx₂ r) ∧ idx₁ m < idx₂ m := Iff.rfl

theorem isLexRight_def {k n : ℕ} (idx₁ idx₂ : Fin k → Fin n) :
    IsLexRight idx₁ idx₂ ↔ IsLexLeft idx₂ idx₁ := Iff.rfl

/-- Computable decidability of `IsLexLeft`. -/
instance instDecidableIsLexLeft {k n : ℕ} (idx₁ idx₂ : Fin k → Fin n) :
    Decidable (IsLexLeft idx₁ idx₂) :=
  inferInstanceAs
    (Decidable (∃ m : Fin k, (∀ r : Fin k, r < m → idx₁ r = idx₂ r) ∧ idx₁ m < idx₂ m))

/-- Computable decidability of `IsLexRight`. -/
instance instDecidableIsLexRight {k n : ℕ} (idx₁ idx₂ : Fin k → Fin n) :
    Decidable (IsLexRight idx₁ idx₂) :=
  instDecidableIsLexLeft idx₂ idx₁

/-- `IsLexLeft` is irreflexive. -/
theorem isLexLeft_irrefl {k n : ℕ} (idx : Fin k → Fin n) : ¬ IsLexLeft idx idx :=
  fun ⟨_, _, h⟩ ↦ lt_irrefl _ h

/-- `IsLexLeft` is asymmetric. -/
theorem isLexLeft_asymm {k n : ℕ} {idx₁ idx₂ : Fin k → Fin n}
    (h₁ : IsLexLeft idx₁ idx₂) (h₂ : IsLexLeft idx₂ idx₁) : False := by
  rcases h₁ with ⟨m₁, heq₁, hlt₁⟩
  rcases h₂ with ⟨m₂, heq₂, hlt₂⟩
  rcases lt_trichotomy m₁ m₂ with hm | rfl | hm
  · exact hlt₁.ne (heq₂ m₁ hm).symm
  · exact hlt₁.asymm hlt₂
  · exact hlt₂.ne (heq₁ m₂ hm).symm

/-- `IsLexLeft` is transitive. -/
theorem isLexLeft_trans {k n : ℕ} {idx₁ idx₂ idx₃ : Fin k → Fin n}
    (h₁₂ : IsLexLeft idx₁ idx₂) (h₂₃ : IsLexLeft idx₂ idx₃) : IsLexLeft idx₁ idx₃ := by
  rcases h₁₂ with ⟨m₁, heq₁, hlt₁⟩
  rcases h₂₃ with ⟨m₂, heq₂, hlt₂⟩
  rcases lt_trichotomy m₁ m₂ with hm | rfl | hm
  · exact ⟨m₁, fun r hr ↦ (heq₁ r hr).trans (heq₂ r (hr.trans hm)),
      (heq₂ m₁ hm) ▸ hlt₁⟩
  · exact ⟨m₁, fun r hr ↦ (heq₁ r hr).trans (heq₂ r hr), hlt₁.trans hlt₂⟩
  · exact ⟨m₂, fun r hr ↦ (heq₁ r (hr.trans hm)).trans (heq₂ r hr),
      (heq₁ m₂ hm).symm ▸ hlt₂⟩

/-- Two distinct index sequences are comparable under `IsLexLeft`. -/
theorem isLexLeft_trichotomous {k n : ℕ} (idx₁ idx₂ : Fin k → Fin n) :
    IsLexLeft idx₁ idx₂ ∨ idx₁ = idx₂ ∨ IsLexLeft idx₂ idx₁ := by
  classical
  by_cases heq : idx₁ = idx₂
  · exact Or.inr (Or.inl heq)
  · let D : Finset (Fin k) := Finset.univ.filter fun m ↦ idx₁ m ≠ idx₂ m
    have hD : D.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      apply heq
      funext r
      by_contra hne
      have hr : r ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩
      rw [h0] at hr
      exact Finset.notMem_empty r hr
    let m := D.min' hD
    have hm_mem : idx₁ m ≠ idx₂ m := (Finset.mem_filter.mp (D.min'_mem hD)).2
    have hprev : ∀ r : Fin k, r < m → idx₁ r = idx₂ r := fun r hr ↦ by
      by_contra hne
      exact hr.not_ge (D.min'_le r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩))
    rcases lt_or_gt_of_ne hm_mem with hlt | hgt
    · exact Or.inl ⟨m, hprev, hlt⟩
    · exact Or.inr (Or.inr ⟨m, fun r hr ↦ (hprev r hr).symm, hgt⟩)

/-- Strict lexicographic order on pairs `Fin n × Fin n`. -/
@[expose] def PairLexLt {n : ℕ} (p q : Fin n × Fin n) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- Weak lexicographic order on pairs `Fin n × Fin n`. -/
@[expose] def PairLexLe {n : ℕ} (p q : Fin n × Fin n) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

@[simp, grind =] theorem pairLexLt_iff {n : ℕ} (p q : Fin n × Fin n) :
    PairLexLt p q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := Iff.rfl

@[simp, grind =] theorem pairLexLe_iff {n : ℕ} (p q : Fin n × Fin n) :
    PairLexLe p q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2) := Iff.rfl

/-- Computable decidability of `PairLexLt`. -/
instance instDecidablePairLexLt {n : ℕ} (p q : Fin n × Fin n) : Decidable (PairLexLt p q) :=
  inferInstanceAs (Decidable (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)))

/-- Computable decidability of `PairLexLe`. -/
instance instDecidablePairLexLe {n : ℕ} (p q : Fin n × Fin n) : Decidable (PairLexLe p q) :=
  inferInstanceAs (Decidable (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)))

/-- `IsLexLeft` on 2-element sequences `![p.1, p.2]` coincides with `PairLexLt p q`. -/
theorem isLexLeft_vec2_iff {n : ℕ} (p q : Fin n × Fin n) :
    IsLexLeft ![p.1, p.2] ![q.1, q.2] ↔ PairLexLt p q := by
  rw [isLexLeft_def, pairLexLt_iff]
  constructor
  · rintro ⟨m, heq, hlt⟩
    fin_cases m
    · exact Or.inl hlt
    · exact Or.inr ⟨heq 0 (by decide), hlt⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact ⟨0, fun r hr ↦ absurd hr (Fin.not_lt_zero r), h1⟩
    · refine ⟨1, fun r hr ↦ ?_, h2⟩
      fin_cases r
      · exact h1
      · exact absurd hr (lt_irrefl _)

/-- `IsLexLeft` on 3-element sequences matches standard 3-tuple lexicographic order. -/
theorem isLexLeft_vec3_iff {n : ℕ} (a₁ b₁ c₁ a₂ b₂ c₂ : Fin n) :
    IsLexLeft ![a₁, b₁, c₁] ![a₂, b₂, c₂] ↔
      a₁ < a₂ ∨ (a₁ = a₂ ∧ (b₁ < b₂ ∨ (b₁ = b₂ ∧ c₁ < c₂))) := by
  rw [isLexLeft_def]
  constructor
  · rintro ⟨m, heq, hlt⟩
    fin_cases m
    · exact Or.inl hlt
    · exact Or.inr ⟨heq 0 (by decide), Or.inl hlt⟩
    · exact Or.inr ⟨heq 0 (by decide), Or.inr ⟨heq 1 (by decide), hlt⟩⟩
  · rintro (ha | ⟨ha, hb | ⟨hb, hc⟩⟩)
    · exact ⟨0, fun r hr ↦ absurd hr (Fin.not_lt_zero r), ha⟩
    · refine ⟨1, fun r hr ↦ ?_, hb⟩
      fin_cases r
      · exact ha
      · exact absurd hr (lt_irrefl _)
      · exact absurd hr (by decide)
    · refine ⟨2, fun r hr ↦ ?_, hc⟩
      fin_cases r
      · exact ha
      · exact hb
      · exact absurd hr (lt_irrefl _)

/-- `PairLexLt` is irreflexive. -/
theorem pairLexLt_irrefl {n : ℕ} (p : Fin n × Fin n) : ¬ PairLexLt p p := by
  rw [pairLexLt_iff]; rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

/-- `PairLexLt` is asymmetric. -/
theorem pairLexLt_asymm {n : ℕ} {p q : Fin n × Fin n}
    (hpq : PairLexLt p q) (hqp : PairLexLt q p) : False :=
  isLexLeft_asymm ((isLexLeft_vec2_iff p q).mpr hpq) ((isLexLeft_vec2_iff q p).mpr hqp)

/-- `PairLexLt` is transitive. -/
theorem pairLexLt_trans {n : ℕ} {p q r : Fin n × Fin n}
    (hpq : PairLexLt p q) (hqr : PairLexLt q r) : PairLexLt p r :=
  (isLexLeft_vec2_iff p r).mp
    (isLexLeft_trans ((isLexLeft_vec2_iff p q).mpr hpq) ((isLexLeft_vec2_iff q r).mpr hqr))

/-- `PairLexLe` is reflexive. -/
theorem pairLexLe_refl {n : ℕ} (p : Fin n × Fin n) : PairLexLe p p :=
  Or.inr ⟨rfl, le_rfl⟩

/-- Strict lexicographic order on pairs implies weak lexicographic order. -/
theorem pairLexLe_of_lt {n : ℕ} {p q : Fin n × Fin n} (h : PairLexLt p q) : PairLexLe p q := by
  rcases h with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, h2.le⟩

/-- `PairLexLe` is transitive. -/
theorem pairLexLe_trans {n : ℕ} {p q r : Fin n × Fin n}
    (hpq : PairLexLe p q) (hqr : PairLexLe q r) : PairLexLe p r := by
  rcases hpq with h1 | ⟨h1, h2⟩
  · rcases hqr with h3 | ⟨h3, _⟩
    · exact Or.inl (h1.trans h3)
    · exact Or.inl (h3 ▸ h1)
  · rcases hqr with h3 | ⟨h3, h4⟩
    · exact Or.inl (h1.symm ▸ h3)
    · exact Or.inr ⟨h1.trans h3, h2.trans h4⟩

/-- `PairLexLe` is antisymmetric. -/
theorem pairLexLe_antisymm {n : ℕ} {p q : Fin n × Fin n}
    (hpq : PairLexLe p q) (hqp : PairLexLe q p) : p = q := by
  rcases hpq with h1 | ⟨h1, h2⟩
  · rcases hqp with h3 | ⟨h3, _⟩
    · exact absurd (h1.trans h3) (lt_irrefl _)
    · exact absurd (h3 ▸ h1) (lt_irrefl _)
  · rcases hqp with h3 | ⟨_, h4⟩
    · exact absurd (h1 ▸ h3) (lt_irrefl _)
    · exact Prod.ext h1 (le_antisymm h2 h4)

/-- `PairLexLe` is total. -/
theorem pairLexLe_total {n : ℕ} (p q : Fin n × Fin n) : PairLexLe p q ∨ PairLexLe q p := by
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total p.2 q.2 with h2 | h2
    · exact Or.inl (Or.inr ⟨h, h2⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h2⟩)
  · exact Or.inr (Or.inl h)

/-- Negation of `PairLexLt` is equivalent to the reversed weak order `PairLexLe`. -/
theorem not_pairLexLt_iff_pairLexLe {n : ℕ} (p q : Fin n × Fin n) :
    ¬ PairLexLt p q ↔ PairLexLe q p := by
  rw [pairLexLt_iff, pairLexLe_iff]
  constructor
  · intro h
    push Not at h
    rcases lt_or_eq_of_le h.1 with hgt | heq
    · exact Or.inl hgt
    · exact Or.inr ⟨heq, h.2 heq.symm⟩
  · rintro (h | ⟨h1, h2⟩) (h' | ⟨h1', h2'⟩)
    · exact h.asymm h'
    · exact h.ne h1'.symm
    · exact h'.ne h1.symm
    · exact h2.not_gt h2'

/-- Strict lexicographic order is weak order without the converse weak relation. -/
theorem pairLexLt_iff_le_not_le {n : ℕ} (p q : Fin n × Fin n) :
    PairLexLt p q ↔ PairLexLe p q ∧ ¬ PairLexLe q p :=
  ⟨fun h ↦ ⟨pairLexLe_of_lt h, fun hqp ↦ (not_pairLexLt_iff_pairLexLe p q).mpr hqp h⟩,
   fun ⟨_, h⟩ ↦ by
     by_contra hnot
     exact h ((not_pairLexLt_iff_pairLexLe p q).mp hnot)⟩

/-- Strict followed by weak lexicographic order on pairs yields strict order. -/
theorem pairLexLt_of_lt_of_le {n : ℕ} {p q r : Fin n × Fin n}
    (hpq : PairLexLt p q) (hqr : PairLexLe q r) : PairLexLt p r := by
  rcases hqr with hq | ⟨hq1, hq2⟩
  · rcases hpq with hp | ⟨hp1, _⟩
    · exact Or.inl (hp.trans hq)
    · exact Or.inl (hp1 ▸ hq)
  · rcases hpq with hp | ⟨hp1, hp2⟩
    · exact Or.inl (hq1 ▸ hp)
    · exact Or.inr ⟨hp1.trans hq1, lt_of_lt_of_le hp2 hq2⟩

/-- Weak followed by strict lexicographic order on pairs yields strict order. -/
theorem pairLexLt_of_le_of_lt {n : ℕ} {p q r : Fin n × Fin n}
    (hpq : PairLexLe p q) (hqr : PairLexLt q r) : PairLexLt p r := by
  rcases hpq with hp | ⟨hp1, hp2⟩
  · rcases hqr with hq | ⟨hq1, _⟩
    · exact Or.inl (hp.trans hq)
    · exact Or.inl (hq1 ▸ hp)
  · rcases hqr with hq | ⟨hq1, hq2⟩
    · exact Or.inl (hp1.symm ▸ hq)
    · exact Or.inr ⟨hp1.trans hq1, lt_of_le_of_lt hp2 hq2⟩

end LexicographicOrder

section PermLexOrder

/-- `ω₁` is lexicographically smaller than `ω₂` as one-line permutations in `Perm (Fin n)`. -/
@[expose] def IsLexLt {n : ℕ} (ω₁ ω₂ : Perm (Fin n)) : Prop :=
  IsLexLeft ω₁ ω₂

theorem isLexLt_def {n : ℕ} (ω₁ ω₂ : Perm (Fin n)) :
    IsLexLt ω₁ ω₂ ↔ IsLexLeft ω₁ ω₂ := Iff.rfl

/-- Computable decidability of `IsLexLt`. -/
instance instDecidableIsLexLt {n : ℕ} (ω₁ ω₂ : Perm (Fin n)) : Decidable (IsLexLt ω₁ ω₂) :=
  instDecidableIsLexLeft ω₁ ω₂

/-- `IsLexLt` is irreflexive. -/
theorem isLexLt_irrefl {n : ℕ} (ω : Perm (Fin n)) : ¬ IsLexLt ω ω :=
  isLexLeft_irrefl ω

/-- `IsLexLt` is transitive. -/
theorem isLexLt_trans {n : ℕ} {ω₁ ω₂ ω₃ : Perm (Fin n)}
    (h₁₂ : IsLexLt ω₁ ω₂) (h₂₃ : IsLexLt ω₂ ω₃) : IsLexLt ω₁ ω₃ :=
  isLexLeft_trans h₁₂ h₂₃

/-- Swapping two positions `i < j` with `ω i < ω j` strictly increases `ω` in lexicographic order.
-/
theorem isLexLt_mul_swap {n : ℕ} (ω : Perm (Fin n)) {i j : Fin n} (hij : i < j)
    (hval : ω i < ω j) : IsLexLt ω (ω * Equiv.swap i j) := by
  refine ⟨i, fun r hr ↦ ?_, by simp [hval]⟩
  have hri : r ≠ i := hr.ne
  have hrj : r ≠ j := (hr.trans hij).ne
  simp [Equiv.swap_apply_of_ne_of_ne hri hrj]

/-- Swapping two positions `i < j` with `ω j < ω i` strictly decreases `ω` in lexicographic order.
-/
theorem mul_swap_isLexLt {n : ℕ} (ω : Perm (Fin n)) {i j : Fin n} (hij : i < j)
    (hval : ω j < ω i) : IsLexLt (ω * Equiv.swap i j) ω := by
  refine ⟨i, fun r hr ↦ ?_, by simp [hval]⟩
  have hri : r ≠ i := hr.ne
  have hrj : r ≠ j := (hr.trans hij).ne
  simp [Equiv.swap_apply_of_ne_of_ne hri hrj]

end PermLexOrder

/-! ### 4. Examples 2.2 and 2.4 from Section 2 -/

section Section2Examples

open Equiv.Perm

/-- On `Fin 7`, the permutation `4213756` (`ofWord [3, 1, 0, 2, 6, 4, 5]`) contains `123` (via
entries `156`) and avoids `4231`. -/
theorem example2_2 :
    let ω : Perm (Fin 7) := ofWord [3, 1, 0, 2, 6, 4, 5] (by decide)
    ω.ContainsPattern PatternPerm.perm123 ∧ ω.AvoidsPattern perm4231 := by
  dsimp only
  let ω : Perm (Fin 7) := ofWord [3, 1, 0, 2, 6, 4, 5] (by decide)
  refine ⟨(containsPattern_perm123_iff ω).mpr ⟨2, 5, 6, by decide, by decide, by decide, by decide⟩,
    ?_⟩
  rw [avoidsPattern_perm4231_iff]
  intro i j k l hij hjk hkl ⟨hlj, hjk', hki⟩
  fin_cases j <;> fin_cases k <;>
    first
    | exact absurd hjk (by decide)
    | exact absurd hjk' (by decide)
    | (fin_cases i <;>
        first
        | exact absurd hij (by decide)
        | exact absurd hki (by decide)
        | (fin_cases l <;>
            first
            | exact absurd hkl (by decide)
            | exact absurd hlj (by decide)))

/-- On `Fin 6`, in `365421` (`ofWord [2, 5, 4, 3, 1, 0]`), the entries `321` (indices `0, 4, 5`)
are lexicographically left of the entries `654` (indices `1, 2, 3`). -/
theorem example2_4 :
    let ω : Perm (Fin 6) := ofWord [2, 5, 4, 3, 1, 0] (by decide)
    let idx₁ : Fin 3 → Fin 6 := ![0, 4, 5]
    let idx₂ : Fin 3 → Fin 6 := ![1, 2, 3]
    (∀ t : Fin 3, (ω (idx₁ t)).val = [2, 1, 0][t.val]) ∧
      (∀ t : Fin 3, (ω (idx₂ t)).val = [5, 4, 3][t.val]) ∧
      IsLexLeft idx₁ idx₂ := by
  refine ⟨fun t ↦ by fin_cases t <;> rfl, fun t ↦ by fin_cases t <;> rfl, ?_⟩
  rw [isLexLeft_vec3_iff]
  exact Or.inl (by decide)

end Section2Examples

/-! ### 5. Non-terminal `54312` invariant -/

section NoTerminal54312

/-- A permutation `ω : Perm (Fin n)` satisfies `NoTerminal54312` when every `54312` subsequence
`(i₁, i₂, i₃, i₄, i₅)` is followed by some index `i₆ > i₅` with `ω i₆ < ω i₄`. -/
@[expose] def NoTerminal54312 {n : ℕ} (ω : Perm (Fin n)) : Prop :=
  ∀ i₁ i₂ i₃ i₄ i₅ : Fin n, i₁ < i₂ → i₂ < i₃ → i₃ < i₄ → i₄ < i₅ →
    ω i₄ < ω i₅ → ω i₅ < ω i₃ → ω i₃ < ω i₂ → ω i₂ < ω i₁ →
    ∃ i₆ : Fin n, i₅ < i₆ ∧ ω i₆ < ω i₄

theorem noTerminal54312_def {n : ℕ} (ω : Perm (Fin n)) :
    NoTerminal54312 ω ↔
      ∀ i₁ i₂ i₃ i₄ i₅ : Fin n, i₁ < i₂ → i₂ < i₃ → i₃ < i₄ → i₄ < i₅ →
        ω i₄ < ω i₅ → ω i₅ < ω i₃ → ω i₃ < ω i₂ → ω i₂ < ω i₁ →
        ∃ i₆ : Fin n, i₅ < i₆ ∧ ω i₆ < ω i₄ := Iff.rfl

/-- Computable decidability of `NoTerminal54312`. -/
instance instDecidableNoTerminal54312 {n : ℕ} (ω : Perm (Fin n)) :
    Decidable (NoTerminal54312 ω) :=
  inferInstanceAs (Decidable
    (∀ i₁ i₂ i₃ i₄ i₅ : Fin n, i₁ < i₂ → i₂ < i₃ → i₃ < i₄ → i₄ < i₅ →
      ω i₄ < ω i₅ → ω i₅ < ω i₃ → ω i₃ < ω i₂ → ω i₂ < ω i₁ →
      ∃ i₆ : Fin n, i₅ < i₆ ∧ ω i₆ < ω i₄))

/-- Any `54312`-avoiding permutation vacuously satisfies `NoTerminal54312`. -/
theorem NoTerminal54312.of_avoidsPattern_perm54312 {n : ℕ} {ω : Perm (Fin n)}
    (h : ω.AvoidsPattern perm54312) : NoTerminal54312 ω := by
  rw [avoidsPattern_perm54312_iff] at h
  intro i₁ i₂ i₃ i₄ i₅ h12 h23 h34 h45 h45v h53v h32v h21v
  exact absurd ⟨h45v, h53v, h32v, h21v⟩ (h i₁ i₂ i₃ i₄ i₅ h12 h23 h34 h45)

/-- Any `4321`-avoiding permutation satisfies `NoTerminal54312` (since `4321 ≤ 54312`). -/
theorem NoTerminal54312.of_avoidsPattern_perm4321 {n : ℕ} {ω : Perm (Fin n)}
    (h : ω.AvoidsPattern perm4321) : NoTerminal54312 ω :=
  NoTerminal54312.of_avoidsPattern_perm54312 (avoidsPattern_perm54312_of_avoids_perm4321 h)

/-- Once `4231` is avoided, `NoTerminal54312` implies full `54312`-avoidance. -/
theorem avoidsPattern_perm54312_of_noTerminal54312_of_avoids_perm4231 {n : ℕ} {ω : Perm (Fin n)}
    (h54312 : NoTerminal54312 ω) (h4231 : ω.AvoidsPattern perm4231) :
    ω.AvoidsPattern perm54312 := by
  rw [avoidsPattern_perm54312_iff]
  rw [avoidsPattern_perm4231_iff] at h4231
  intro i₁ i₂ i₃ i₄ i₅ h12 h23 h34 h45 ⟨h45v, h53v, h32v, h21v⟩
  obtain ⟨i₆, h56, h64v⟩ := h54312 i₁ i₂ i₃ i₄ i₅ h12 h23 h34 h45 h45v h53v h32v h21v
  exact h4231 i₁ i₄ i₅ i₆ ((h12.trans h23).trans h34) h45 h56
    ⟨h64v, h45v, (h53v.trans h32v).trans h21v⟩

/-- Once `4321` is avoided, `NoTerminal54312` implies full `54312`-avoidance. -/
theorem avoidsPattern_perm54312_of_noTerminal54312_of_avoids_perm4321 {n : ℕ} {ω : Perm (Fin n)}
    (h54312 : NoTerminal54312 ω) (h4321 : ω.AvoidsPattern perm4321) :
    ω.AvoidsPattern perm54312 := by
  rw [avoidsPattern_perm54312_iff]
  rw [avoidsPattern_perm4321_iff] at h4321
  intro i₁ i₂ i₃ i₄ i₅ h12 h23 h34 h45 ⟨h45v, h53v, h32v, h21v⟩
  obtain ⟨i₆, h56, h64v⟩ := h54312 i₁ i₂ i₃ i₄ i₅ h12 h23 h34 h45 h45v h53v h32v h21v
  exact h4321 i₁ i₃ i₅ i₆ (h12.trans h23) (h34.trans h45) h56
    ⟨h64v.trans h45v, h53v, h32v.trans h21v⟩

end NoTerminal54312

end Papers.arxiv_2608_21684
