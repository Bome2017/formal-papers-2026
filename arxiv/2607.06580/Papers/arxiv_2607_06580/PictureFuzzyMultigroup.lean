module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiwo O. Sangodapo, "Picture Fuzzy
   Multigroups", arXiv:2607.06580 (v1), https://arxiv.org/abs/2607.06580. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06580.PictureFuzzyMultiset
public import Papers.arxiv_2607_06580.PictureFuzzySubgroup
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Picture Fuzzy Multigroups, Cut Subgroups, and Core Subgroups

This module formalizes Section 3 (Definition 3.3, Theorem 3.2, Theorem 3.3 (i)–(vii), Theorem 3.4,
Definition 3.4 & Theorem 3.5, and Definition 3.5 & Theorem 3.6) of Taiwo O. Sangodapo,
*Picture Fuzzy Multigroups* (`PFMG.tex`, `arXiv:2607.06580v1`),
under standard Lean axioms:

1. **Picture fuzzy multigroups (`IsPictureFuzzyMultigroup`, `PictureFuzzyMultigroup`)**:
   formalizes Definition 3.3 via zero-padded positive, neutral, and negative count inequalities
   under group multiplication and inversion at every index `k : ℕ`.
2. **Inversion invariance and elementary bounds (Theorems 3.2, 3.3 (i)–(vii), and 3.4)**:
   proves equality of zero-padded count sequences and count lengths under bidirectional inversion
   monotonicity, exact inversion invariance (`posCount_inv`, `neuCount_inv`, `negCount_inv`),
   extremality at the group identity (`1 : C`), power monotonicity for `n : ℕ` and `m : ℤ`,
   zero-padded inverse symmetry `D.CountEq D.inv`, and the single-condition `g₁ * g₂⁻¹`
   characterization (`isPictureFuzzyMultigroup_iff_mul_inv`).
3. **`(d, r, s, t)`-cut subgroups and core subgroup (Definitions 3.4–3.5, Theorems 3.5–3.6)**:
   defines both the existential level cut `levelCutSet` and the universal level cut
   `uniformCutSet`, equips both with `Subgroup C` structures (`levelCutSubgroup` and
   `uniformCutSubgroup`), defines the identity-level core `coreSet` (`D*`), and proves that
   `coreSubgroup` is a subgroup of `C`.
4. **Non-abelian witness on `Equiv.Perm (Fin 3)`**: constructs `permFinThreeWitness` with uniform
   count length `2` and strictly positive positive, neutral, negative, and refusal grades at every
   entry, and identifies its `coreSubgroup` with `alternatingGroup (Fin 3)`.

## Main declarations

- `Papers.«arxiv-2607.06580».IsPictureFuzzyMultigroup`,
  `Papers.«arxiv-2607.06580».isPictureFuzzyMultigroup_iff`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultigroup`.
- `Papers.«arxiv-2607.06580».countEq_inv_of_inv_mono`,
  `Papers.«arxiv-2607.06580».countLen_inv_eq_of_inv_mono`,
  `Papers.«arxiv-2607.06580».IsPictureFuzzyMultigroup.posCount_inv`,
  `Papers.«arxiv-2607.06580».IsPictureFuzzyMultigroup.neuCount_inv`,
  `Papers.«arxiv-2607.06580».IsPictureFuzzyMultigroup.negCount_inv`,
  `Papers.«arxiv-2607.06580».IsPictureFuzzyMultigroup.countLen_inv_eq_of_uniform`,
  `Papers.«arxiv-2607.06580».IsPictureFuzzyMultigroup.countLen_inv_eq_of_last_pos`.
- `Papers.«arxiv-2607.06580».IsPictureFuzzyMultigroup.posCount_le_one`,
  `Papers.«arxiv-2607.06580».IsPictureFuzzyMultigroup.neuCount_le_one`,
  `Papers.«arxiv-2607.06580».IsPictureFuzzyMultigroup.one_le_negCount`,
  `Papers.«arxiv-2607.06580».IsPictureFuzzyMultigroup.posCount_le_pow`,
  `Papers.«arxiv-2607.06580».IsPictureFuzzyMultigroup.posCount_le_zpow`,
  `Papers.«arxiv-2607.06580».IsPictureFuzzyMultigroup.neuCount_le_pow`,
  `Papers.«arxiv-2607.06580».IsPictureFuzzyMultigroup.neuCount_le_zpow`,
  `Papers.«arxiv-2607.06580».IsPictureFuzzyMultigroup.negCount_pow_le`,
  `Papers.«arxiv-2607.06580».IsPictureFuzzyMultigroup.negCount_zpow_le`,
  `Papers.«arxiv-2607.06580».IsPictureFuzzyMultigroup.le_inv`,
  `Papers.«arxiv-2607.06580».IsPictureFuzzyMultigroup.inv_le`,
  `Papers.«arxiv-2607.06580».IsPictureFuzzyMultigroup.countEq_inv`.
- `Papers.«arxiv-2607.06580».isPictureFuzzyMultigroup_iff_mul_inv`.
- `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.levelCutSet`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.uniformCutSet`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.levelCutSubgroup`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.uniformCutSubgroup`.
- `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.coreSet`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.coreSubgroup`.
- `Papers.«arxiv-2607.06580».PictureFuzzyMultigroup.ofSubgroup`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultigroup.permFinThreeWitness`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultigroup.permFinThreeWitness_strict_grades`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultigroup.permFinThreeWitness_coreSubgroup`.

## Source correspondence

All references are to `PFMG.tex` (`arXiv:2607.06580v1`):

- Definition 3.3 (`PFMG.tex:307–317`): `IsPictureFuzzyMultigroup`,
  `isPictureFuzzyMultigroup_iff`, `PictureFuzzyMultigroup`.
- Theorem 3.2 (`PFMG.tex:319–333`): `countEq_inv_of_inv_mono`, `countLen_inv_eq_of_inv_mono`,
  `IsPictureFuzzyMultigroup.posCount_inv`, `IsPictureFuzzyMultigroup.neuCount_inv`,
  `IsPictureFuzzyMultigroup.negCount_inv`, `IsPictureFuzzyMultigroup.countLen_inv_eq_of_uniform`,
  `IsPictureFuzzyMultigroup.countLen_inv_eq_of_last_pos`.
- Theorem 3.3 (i)–(vii) (`PFMG.tex:335–345`, proof at `PFMG.tex:347–392`):
  `IsPictureFuzzyMultigroup.posCount_le_one`, `IsPictureFuzzyMultigroup.neuCount_le_one`,
  `IsPictureFuzzyMultigroup.one_le_negCount`, `IsPictureFuzzyMultigroup.posCount_le_pow`,
  `IsPictureFuzzyMultigroup.posCount_le_zpow`, `IsPictureFuzzyMultigroup.neuCount_le_pow`,
  `IsPictureFuzzyMultigroup.neuCount_le_zpow`, `IsPictureFuzzyMultigroup.negCount_pow_le`,
  `IsPictureFuzzyMultigroup.negCount_zpow_le`, `IsPictureFuzzyMultigroup.le_inv`,
  `IsPictureFuzzyMultigroup.inv_le`, `IsPictureFuzzyMultigroup.countEq_inv`.
- Theorem 3.4 (`PFMG.tex:394–396`, proof at `PFMG.tex:398–448`):
  `IsPictureFuzzyMultigroup.min_le_posCount_mul_inv`,
  `IsPictureFuzzyMultigroup.min_le_neuCount_mul_inv`,
  `IsPictureFuzzyMultigroup.negCount_mul_inv_le_max`, `isPictureFuzzyMultigroup_iff_mul_inv`.
- Definition 3.4 & Theorem 3.5 (`PFMG.tex:450–460`): `PictureFuzzyMultiset.levelCutSet`,
  `PictureFuzzyMultiset.uniformCutSet`, `PictureFuzzyMultiset.levelCutSubgroup`,
  `PictureFuzzyMultiset.uniformCutSubgroup`.
- Definition 3.5 & Theorem 3.6 (`PFMG.tex:462–497`): `PictureFuzzyMultiset.coreSet`,
  `PictureFuzzyMultiset.coreSubgroup`.
-/

public section

namespace Papers.arxiv_2607_06580

section PictureFuzzyMultigroupPred

variable {C : Type*} [Group C]

/-- A picture fuzzy multiset `D : PictureFuzzyMultiset C` over a group `C` is a picture fuzzy
multigroup (`PFMG(C)`, Definition 3.3 of `PFMG.tex`) if for all `g₁, g₂ : C` and `k : ℕ`:
- (i) `min (D.posCount g₁ k) (D.posCount g₂ k) ≤ D.posCount (g₁ * g₂) k`,
- (ii) `D.posCount g₁ k ≤ D.posCount g₁⁻¹ k`,
- (iii) `min (D.neuCount g₁ k) (D.neuCount g₂ k) ≤ D.neuCount (g₁ * g₂) k`,
- (iv) `D.neuCount g₁ k ≤ D.neuCount g₁⁻¹ k`,
- (v) `D.negCount (g₁ * g₂) k ≤ max (D.negCount g₁ k) (D.negCount g₂ k)`,
- (vi) `D.negCount g₁⁻¹ k ≤ D.negCount g₁ k`. -/
def IsPictureFuzzyMultigroup (D : PictureFuzzyMultiset C) : Prop :=
  ∀ g₁ g₂ : C, ∀ k : ℕ,
    min (D.posCount g₁ k) (D.posCount g₂ k) ≤ D.posCount (g₁ * g₂) k ∧
    D.posCount g₁ k ≤ D.posCount g₁⁻¹ k ∧
    min (D.neuCount g₁ k) (D.neuCount g₂ k) ≤ D.neuCount (g₁ * g₂) k ∧
    D.neuCount g₁ k ≤ D.neuCount g₁⁻¹ k ∧
    D.negCount (g₁ * g₂) k ≤ max (D.negCount g₁ k) (D.negCount g₂ k) ∧
    D.negCount g₁⁻¹ k ≤ D.negCount g₁ k

/-- Simp characterization of `IsPictureFuzzyMultigroup`. -/
@[simp, grind =]
theorem isPictureFuzzyMultigroup_iff (D : PictureFuzzyMultiset C) :
    IsPictureFuzzyMultigroup D ↔
      ∀ g₁ g₂ : C, ∀ k : ℕ,
        min (D.posCount g₁ k) (D.posCount g₂ k) ≤ D.posCount (g₁ * g₂) k ∧
        D.posCount g₁ k ≤ D.posCount g₁⁻¹ k ∧
        min (D.neuCount g₁ k) (D.neuCount g₂ k) ≤ D.neuCount (g₁ * g₂) k ∧
        D.neuCount g₁ k ≤ D.neuCount g₁⁻¹ k ∧
        D.negCount (g₁ * g₂) k ≤ max (D.negCount g₁ k) (D.negCount g₂ k) ∧
        D.negCount g₁⁻¹ k ≤ D.negCount g₁ k :=
  Iff.rfl

/-- **Theorem 3.2 (zero-padded count equality)** (`PFMG.tex:319–333`): if inversion is monotone
for positive and neutral counts and antitone for negative counts everywhere, then `D` and `D.inv`
have identical zero-padded count sequences. -/
theorem countEq_inv_of_inv_mono (D : PictureFuzzyMultiset C)
    (h : ∀ g : C, ∀ k : ℕ, D.posCount g k ≤ D.posCount g⁻¹ k ∧
      D.neuCount g k ≤ D.neuCount g⁻¹ k ∧ D.negCount g⁻¹ k ≤ D.negCount g k) :
    D.CountEq D.inv := by
  rw [PictureFuzzyMultiset.countEq_iff]
  intro g k
  have hg := h g k
  have hginv := h g⁻¹ k
  rw [_root_.inv_inv] at hginv
  rw [PictureFuzzyMultiset.posCount_inv, PictureFuzzyMultiset.neuCount_inv,
    PictureFuzzyMultiset.negCount_inv]
  exact ⟨le_antisymm hg.1 hginv.1, le_antisymm hg.2.1 hginv.2.1, le_antisymm hginv.2.2 hg.2.2⟩

/-- **Theorem 3.2** (`PFMG.tex:319–333`): bidirectional inversion monotonicity at `g` and `g⁻¹`
forces equality of the zero-padded count grades at all `k : ℕ`, and equality of `countLen`
whenever equal positive count sequences imply equal count lengths. -/
theorem countLen_inv_eq_of_inv_mono (D : PictureFuzzyMultiset C) (g : C)
    (hg : ∀ k : ℕ, D.posCount g k ≤ D.posCount g⁻¹ k ∧
      D.neuCount g k ≤ D.neuCount g⁻¹ k ∧ D.negCount g⁻¹ k ≤ D.negCount g k)
    (hginv : ∀ k : ℕ, D.posCount g⁻¹ k ≤ D.posCount g k ∧
      D.neuCount g⁻¹ k ≤ D.neuCount g k ∧ D.negCount g k ≤ D.negCount g⁻¹ k)
    (hlen : (∀ k : ℕ, D.posCount g k = D.posCount g⁻¹ k) → D.countLen g = D.countLen g⁻¹) :
    (∀ k : ℕ, D.posCount g k = D.posCount g⁻¹ k ∧
      D.neuCount g k = D.neuCount g⁻¹ k ∧ D.negCount g k = D.negCount g⁻¹ k) ∧
    D.countLen g = D.countLen g⁻¹ := by
  have hcnt : ∀ k : ℕ, D.posCount g k = D.posCount g⁻¹ k ∧
      D.neuCount g k = D.neuCount g⁻¹ k ∧ D.negCount g k = D.negCount g⁻¹ k :=
    fun k ↦ ⟨le_antisymm (hg k).1 (hginv k).1,
      le_antisymm (hg k).2.1 (hginv k).2.1,
      le_antisymm (hginv k).2.2 (hg k).2.2⟩
  exact ⟨hcnt, hlen fun k ↦ (hcnt k).1⟩

/-- Helper for Theorem 3.2: if every non-empty count sequence has strictly positive trailing
positive grade, then equal zero-padded positive count sequences imply equal `countLen`. -/
theorem countLen_eq_of_posCount_eq_of_last_pos {C : Type*} {D : PictureFuzzyMultiset C}
    (hlast : ∀ x : C, 0 < D.countLen x → 0 < D.posCount x (D.countLen x - 1))
    {g₁ g₂ : C} (hpos : ∀ k : ℕ, D.posCount g₁ k = D.posCount g₂ k) :
    D.countLen g₁ = D.countLen g₂ := by
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have hpos1 : 0 < D.posCount g₁ (D.countLen g₁ - 1) := hlast g₁ (by omega)
    have hzero2 : D.posCount g₂ (D.countLen g₁ - 1) = 0 :=
      D.posCount_eq_zero_of_countLen_le (by omega)
    rw [hpos] at hpos1
    linarith
  · by_contra hlt
    push Not at hlt
    have hpos2 : 0 < D.posCount g₂ (D.countLen g₂ - 1) := hlast g₂ (by omega)
    have hzero1 : D.posCount g₁ (D.countLen g₂ - 1) = 0 :=
      D.posCount_eq_zero_of_countLen_le (by omega)
    rw [← hpos] at hpos2
    linarith

namespace IsPictureFuzzyMultigroup

/-- Positive count grades of a picture fuzzy multigroup are invariant under inversion. -/
theorem posCount_inv {D : PictureFuzzyMultiset C} (hD : IsPictureFuzzyMultigroup D)
    (g : C) (k : ℕ) : D.posCount g⁻¹ k = D.posCount g k :=
  le_antisymm (by simpa using (hD g⁻¹ g⁻¹ k).2.1) (hD g g k).2.1

/-- Neutral count grades of a picture fuzzy multigroup are invariant under inversion. -/
theorem neuCount_inv {D : PictureFuzzyMultiset C} (hD : IsPictureFuzzyMultigroup D)
    (g : C) (k : ℕ) : D.neuCount g⁻¹ k = D.neuCount g k :=
  le_antisymm (by simpa using (hD g⁻¹ g⁻¹ k).2.2.2.1) (hD g g k).2.2.2.1

/-- Negative count grades of a picture fuzzy multigroup are invariant under inversion. -/
theorem negCount_inv {D : PictureFuzzyMultiset C} (hD : IsPictureFuzzyMultigroup D)
    (g : C) (k : ℕ) : D.negCount g⁻¹ k = D.negCount g k :=
  le_antisymm (hD g g k).2.2.2.2.2 (by simpa using (hD g⁻¹ g⁻¹ k).2.2.2.2.2)

/-- Count length symmetry under inversion when `D` has uniform count length. -/
theorem countLen_inv_eq_of_uniform {D : PictureFuzzyMultiset C}
    (_hD : IsPictureFuzzyMultigroup D) {L₀ : ℕ}
    (hunif : ∀ x : C, D.countLen x = L₀) (g : C) :
    D.countLen g = D.countLen g⁻¹ := by
  rw [hunif g, hunif g⁻¹]

/-- Count length symmetry under inversion when every non-empty count sequence has strictly
positive trailing positive grade. -/
theorem countLen_inv_eq_of_last_pos {D : PictureFuzzyMultiset C}
    (hD : IsPictureFuzzyMultigroup D)
    (hlast : ∀ x : C, 0 < D.countLen x → 0 < D.posCount x (D.countLen x - 1)) (g : C) :
    D.countLen g = D.countLen g⁻¹ :=
  countLen_eq_of_posCount_eq_of_last_pos hlast fun k ↦ (hD.posCount_inv g k).symm

/-- **Theorem 3.3(i)** (`PFMG.tex:337`): `PCM_D(e) ≥ PCM_D(g)` at every index `k`. -/
theorem posCount_le_one {D : PictureFuzzyMultiset C} (hD : IsPictureFuzzyMultigroup D)
    (g : C) (k : ℕ) : D.posCount g k ≤ D.posCount 1 k := by
  have h := (hD g g⁻¹ k).1
  rw [mul_inv_cancel, hD.posCount_inv g k, min_self] at h
  exact h

/-- **Theorem 3.3(ii)** (`PFMG.tex:338`): `NeCM_D(e) ≥ NeCM_D(g)` at every index `k`. -/
theorem neuCount_le_one {D : PictureFuzzyMultiset C} (hD : IsPictureFuzzyMultigroup D)
    (g : C) (k : ℕ) : D.neuCount g k ≤ D.neuCount 1 k := by
  have h := (hD g g⁻¹ k).2.2.1
  rw [mul_inv_cancel, hD.neuCount_inv g k, min_self] at h
  exact h

/-- **Theorem 3.3(iii)** (`PFMG.tex:339`): `NCM_D(e) ≤ NCM_D(g)` at every index `k`. -/
theorem one_le_negCount {D : PictureFuzzyMultiset C} (hD : IsPictureFuzzyMultigroup D)
    (g : C) (k : ℕ) : D.negCount 1 k ≤ D.negCount g k := by
  have h := (hD g g⁻¹ k).2.2.2.2.1
  rw [mul_inv_cancel, hD.negCount_inv g k, max_self] at h
  exact h

/-- **Theorem 3.3(iv)** (`PFMG.tex:340`): `PCM_D(g^n) ≥ PCM_D(g)` for all `n : ℕ`. -/
theorem posCount_le_pow {D : PictureFuzzyMultiset C} (hD : IsPictureFuzzyMultigroup D)
    (g : C) (n : ℕ) (k : ℕ) : D.posCount g k ≤ D.posCount (g ^ n) k := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact hD.posCount_le_one g k
  | succ n ih =>
    rw [pow_succ]
    exact (le_min ih le_rfl).trans (hD (g ^ n) g k).1

/-- Integer-power extension of Theorem 3.3(iv): `PCM_D(g^m) ≥ PCM_D(g)` for all `m : ℤ`. -/
theorem posCount_le_zpow {D : PictureFuzzyMultiset C} (hD : IsPictureFuzzyMultigroup D)
    (g : C) (m : ℤ) (k : ℕ) : D.posCount g k ≤ D.posCount (g ^ m) k := by
  cases m with
  | ofNat n =>
    simpa using hD.posCount_le_pow g n k
  | negSucc n =>
    rw [zpow_negSucc, hD.posCount_inv]
    exact hD.posCount_le_pow g (n + 1) k

/-- **Theorem 3.3(v)** (`PFMG.tex:341`): `NeCM_D(g^n) ≥ NeCM_D(g)` for all `n : ℕ`. -/
theorem neuCount_le_pow {D : PictureFuzzyMultiset C} (hD : IsPictureFuzzyMultigroup D)
    (g : C) (n : ℕ) (k : ℕ) : D.neuCount g k ≤ D.neuCount (g ^ n) k := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact hD.neuCount_le_one g k
  | succ n ih =>
    rw [pow_succ]
    exact (le_min ih le_rfl).trans (hD (g ^ n) g k).2.2.1

/-- Integer-power extension of Theorem 3.3(v): `NeCM_D(g^m) ≥ NeCM_D(g)` for all `m : ℤ`. -/
theorem neuCount_le_zpow {D : PictureFuzzyMultiset C} (hD : IsPictureFuzzyMultigroup D)
    (g : C) (m : ℤ) (k : ℕ) : D.neuCount g k ≤ D.neuCount (g ^ m) k := by
  cases m with
  | ofNat n =>
    simpa using hD.neuCount_le_pow g n k
  | negSucc n =>
    rw [zpow_negSucc, hD.neuCount_inv]
    exact hD.neuCount_le_pow g (n + 1) k

/-- **Theorem 3.3(vi)** (`PFMG.tex:342`): `NCM_D(g^n) ≤ NCM_D(g)` for all `n : ℕ`. -/
theorem negCount_pow_le {D : PictureFuzzyMultiset C} (hD : IsPictureFuzzyMultigroup D)
    (g : C) (n : ℕ) (k : ℕ) : D.negCount (g ^ n) k ≤ D.negCount g k := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact hD.one_le_negCount g k
  | succ n ih =>
    rw [pow_succ]
    exact (hD (g ^ n) g k).2.2.2.2.1.trans (max_le ih le_rfl)

/-- Integer-power extension of Theorem 3.3(vi): `NCM_D(g^m) ≤ NCM_D(g)` for all `m : ℤ`. -/
theorem negCount_zpow_le {D : PictureFuzzyMultiset C} (hD : IsPictureFuzzyMultigroup D)
    (g : C) (m : ℤ) (k : ℕ) : D.negCount (g ^ m) k ≤ D.negCount g k := by
  cases m with
  | ofNat n =>
    simpa using hD.negCount_pow_le g n k
  | negSucc n =>
    rw [zpow_negSucc, hD.negCount_inv]
    exact hD.negCount_pow_le g (n + 1) k

/-- **Theorem 3.3(vii)** (`PFMG.tex:343`): `D ⊆ D⁻¹`. -/
theorem le_inv {D : PictureFuzzyMultiset C} (hD : IsPictureFuzzyMultigroup D) :
    D ≤ D.inv := by
  rw [PictureFuzzyMultiset.le_iff]
  intro g k
  rw [PictureFuzzyMultiset.posCount_inv, PictureFuzzyMultiset.neuCount_inv,
    PictureFuzzyMultiset.negCount_inv]
  exact ⟨(hD g g k).2.1, (hD g g k).2.2.2.1, (hD g g k).2.2.2.2.2⟩

/-- Reverse inclusion `D⁻¹ ⊆ D` for a picture fuzzy multigroup. -/
theorem inv_le {D : PictureFuzzyMultiset C} (hD : IsPictureFuzzyMultigroup D) :
    D.inv ≤ D := by
  rw [PictureFuzzyMultiset.le_iff]
  intro g k
  rw [PictureFuzzyMultiset.posCount_inv, PictureFuzzyMultiset.neuCount_inv,
    PictureFuzzyMultiset.negCount_inv, hD.posCount_inv g k, hD.neuCount_inv g k,
    hD.negCount_inv g k]
  exact ⟨le_rfl, le_rfl, le_rfl⟩

/-- Zero-padded count equivalence `D.CountEq D.inv` for a picture fuzzy multigroup. -/
theorem countEq_inv {D : PictureFuzzyMultiset C} (hD : IsPictureFuzzyMultigroup D) :
    D.CountEq D.inv :=
  (PictureFuzzyMultiset.le_antisymm_iff_countEq D D.inv).mp ⟨hD.le_inv, hD.inv_le⟩

/-- Quotient lower bound on positive counts of a picture fuzzy multigroup. -/
theorem min_le_posCount_mul_inv {D : PictureFuzzyMultiset C}
    (hD : IsPictureFuzzyMultigroup D) (g₁ g₂ : C) (k : ℕ) :
    min (D.posCount g₁ k) (D.posCount g₂ k) ≤ D.posCount (g₁ * g₂⁻¹) k := by
  simpa [hD.posCount_inv g₂ k] using (hD g₁ g₂⁻¹ k).1

/-- Quotient lower bound on neutral counts of a picture fuzzy multigroup. -/
theorem min_le_neuCount_mul_inv {D : PictureFuzzyMultiset C}
    (hD : IsPictureFuzzyMultigroup D) (g₁ g₂ : C) (k : ℕ) :
    min (D.neuCount g₁ k) (D.neuCount g₂ k) ≤ D.neuCount (g₁ * g₂⁻¹) k := by
  simpa [hD.neuCount_inv g₂ k] using (hD g₁ g₂⁻¹ k).2.2.1

/-- Quotient upper bound on negative counts of a picture fuzzy multigroup. -/
theorem negCount_mul_inv_le_max {D : PictureFuzzyMultiset C}
    (hD : IsPictureFuzzyMultigroup D) (g₁ g₂ : C) (k : ℕ) :
    D.negCount (g₁ * g₂⁻¹) k ≤ max (D.negCount g₁ k) (D.negCount g₂ k) := by
  simpa [hD.negCount_inv g₂ k] using (hD g₁ g₂⁻¹ k).2.2.2.2.1

end IsPictureFuzzyMultigroup

/-- **Theorem 3.4** (`PFMG.tex:394–396`, repaired): `D` is a picture fuzzy multigroup over `C`
if and only if `min (D.posCount g₁ k) (D.posCount g₂ k) ≤ D.posCount (g₁ * g₂⁻¹) k`,
`min (D.neuCount g₁ k) (D.neuCount g₂ k) ≤ D.neuCount (g₁ * g₂⁻¹) k`, and
`D.negCount (g₁ * g₂⁻¹) k ≤ max (D.negCount g₁ k) (D.negCount g₂ k)` for all `g₁, g₂ : C` and
`k : ℕ`. -/
theorem isPictureFuzzyMultigroup_iff_mul_inv (D : PictureFuzzyMultiset C) :
    IsPictureFuzzyMultigroup D ↔
      ∀ g₁ g₂ : C, ∀ k : ℕ,
        min (D.posCount g₁ k) (D.posCount g₂ k) ≤ D.posCount (g₁ * g₂⁻¹) k ∧
        min (D.neuCount g₁ k) (D.neuCount g₂ k) ≤ D.neuCount (g₁ * g₂⁻¹) k ∧
        D.negCount (g₁ * g₂⁻¹) k ≤ max (D.negCount g₁ k) (D.negCount g₂ k) := by
  refine ⟨fun hD g₁ g₂ k ↦ ⟨hD.min_le_posCount_mul_inv g₁ g₂ k,
    hD.min_le_neuCount_mul_inv g₁ g₂ k, hD.negCount_mul_inv_le_max g₁ g₂ k⟩, fun h ↦ ?_⟩
  have hone : ∀ g : C, ∀ k : ℕ,
      D.posCount g k ≤ D.posCount 1 k ∧ D.neuCount g k ≤ D.neuCount 1 k ∧
      D.negCount 1 k ≤ D.negCount g k := by
    intro g k
    have hgg := h g g k
    rw [mul_inv_cancel, min_self, min_self, max_self] at hgg
    exact hgg
  have hinv : ∀ g : C, ∀ k : ℕ,
      D.posCount g k ≤ D.posCount g⁻¹ k ∧ D.neuCount g k ≤ D.neuCount g⁻¹ k ∧
      D.negCount g⁻¹ k ≤ D.negCount g k := by
    intro g k
    have h1g := h 1 g k
    rw [one_mul, min_eq_right (hone g k).1, min_eq_right (hone g k).2.1,
      max_eq_right (hone g k).2.2] at h1g
    exact h1g
  intro g₁ g₂ k
  have hg := h g₁ g₂⁻¹ k
  rw [_root_.inv_inv] at hg
  have hp : D.posCount g₂⁻¹ k = D.posCount g₂ k :=
    le_antisymm (by simpa using (hinv g₂⁻¹ k).1) (hinv g₂ k).1
  have hn : D.neuCount g₂⁻¹ k = D.neuCount g₂ k :=
    le_antisymm (by simpa using (hinv g₂⁻¹ k).2.1) (hinv g₂ k).2.1
  have hgneg : D.negCount g₂⁻¹ k = D.negCount g₂ k :=
    le_antisymm (hinv g₂ k).2.2 (by simpa using (hinv g₂⁻¹ k).2.2)
  rw [hp, hn, hgneg] at hg
  exact ⟨hg.1, (hinv g₁ k).1, hg.2.1, (hinv g₁ k).2.1, hg.2.2, (hinv g₁ k).2.2⟩

end PictureFuzzyMultigroupPred

/-- A bundled picture fuzzy multigroup over a group `C` (Definition 3.3 of `PFMG.tex`). -/
@[ext]
structure PictureFuzzyMultigroup (C : Type*) [Group C] extends PictureFuzzyMultiset C where
  /-- The underlying picture fuzzy multiset satisfies the picture fuzzy multigroup axioms. -/
  isPictureFuzzyMultigroup' : IsPictureFuzzyMultigroup toPictureFuzzyMultiset

namespace PictureFuzzyMultigroup

variable {C : Type*} [Group C]

/-- Pointwise inclusion preorder on `PictureFuzzyMultigroup C`. -/
instance instPreorder : Preorder (PictureFuzzyMultigroup C) where
  le D E := D.toPictureFuzzyMultiset ≤ E.toPictureFuzzyMultiset
  le_refl _ := le_rfl
  le_trans _ _ _ hDE hEF := hDE.trans hEF

/-- Order characterization on `PictureFuzzyMultigroup C`. -/
@[simp, grind =]
theorem le_iff {D E : PictureFuzzyMultigroup C} :
    D ≤ E ↔ D.toPictureFuzzyMultiset ≤ E.toPictureFuzzyMultiset :=
  Iff.rfl

/-- Every `PictureFuzzyMultigroup C` satisfies `IsPictureFuzzyMultigroup`. -/
theorem isPictureFuzzyMultigroup (D : PictureFuzzyMultigroup C) :
    IsPictureFuzzyMultigroup D.toPictureFuzzyMultiset :=
  D.isPictureFuzzyMultigroup'

end PictureFuzzyMultigroup

section LevelCutsAndCore

variable {C : Type*}

/-- The existential `(d, r, s, t)`-cut set `D[r, s, t, d]` of `D : PictureFuzzyMultiset C`
(Definition 3.4 of `PFMG.tex:450–452`), collecting all `c : C` that attain the thresholds
`r ≤ posCount c k`, `s ≤ neuCount c k`, `negCount c k ≤ t` at some 1-indexed position
`k' = k + 1` with `d ≤ k' ≤ L(c)`. -/
def PictureFuzzyMultiset.levelCutSet (D : PictureFuzzyMultiset C)
    (r s t : ℝ) (d : ℕ) : Set C :=
  {c : C | ∃ k : ℕ, d ≤ k + 1 ∧ k < D.countLen c ∧
    r ≤ D.posCount c k ∧ s ≤ D.neuCount c k ∧ D.negCount c k ≤ t}

/-- Membership characterization for `PictureFuzzyMultiset.levelCutSet`. -/
@[simp, grind =]
theorem PictureFuzzyMultiset.mem_levelCutSet (D : PictureFuzzyMultiset C)
    (r s t : ℝ) (d : ℕ) (c : C) :
    c ∈ D.levelCutSet r s t d ↔
      ∃ k : ℕ, d ≤ k + 1 ∧ k < D.countLen c ∧
        r ≤ D.posCount c k ∧ s ≤ D.neuCount c k ∧ D.negCount c k ≤ t :=
  Iff.rfl

/-- The universal `(d, r, s, t)`-cut set of `D : PictureFuzzyMultiset C`, collecting all `c : C`
with `d ≤ L(c)` that satisfy `r ≤ posCount c k`, `s ≤ neuCount c k`, `negCount c k ≤ t` at
every 1-indexed position `k' = k + 1` with `d ≤ k' ≤ L(c)`. -/
def PictureFuzzyMultiset.uniformCutSet (D : PictureFuzzyMultiset C)
    (r s t : ℝ) (d : ℕ) : Set C :=
  {c : C | d ≤ D.countLen c ∧ ∀ k : ℕ, d ≤ k + 1 → k < D.countLen c →
    r ≤ D.posCount c k ∧ s ≤ D.neuCount c k ∧ D.negCount c k ≤ t}

/-- Membership characterization for `PictureFuzzyMultiset.uniformCutSet`. -/
@[simp, grind =]
theorem PictureFuzzyMultiset.mem_uniformCutSet (D : PictureFuzzyMultiset C)
    (r s t : ℝ) (d : ℕ) (c : C) :
    c ∈ D.uniformCutSet r s t d ↔
      d ≤ D.countLen c ∧ ∀ k : ℕ, d ≤ k + 1 → k < D.countLen c →
        r ≤ D.posCount c k ∧ s ≤ D.neuCount c k ∧ D.negCount c k ≤ t :=
  Iff.rfl

variable [Group C]

/-- **Theorem 3.5 (existential `(d, r, s, t)`-cut subgroup)** (`PFMG.tex:454–460`):
for a picture fuzzy multigroup `D` whose count sequences are monotone in `k` (antitone in
positive and neutral counts, monotone in negative counts), with `0 < r ∨ 0 < s` and
`1 ∈ D.levelCutSet r s t d`, the cut set `D.levelCutSet r s t d` is a subgroup of `C`. -/
def PictureFuzzyMultiset.levelCutSubgroup (D : PictureFuzzyMultiset C)
    (hD : IsPictureFuzzyMultigroup D) (r s t : ℝ) (d : ℕ)
    (hr : 0 < r ∨ 0 < s)
    (hmono : ∀ g : C, ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ →
      D.posCount g k₂ ≤ D.posCount g k₁ ∧
      D.neuCount g k₂ ≤ D.neuCount g k₁ ∧
      D.negCount g k₁ ≤ D.negCount g k₂)
    (hne : 1 ∈ D.levelCutSet r s t d) : Subgroup C where
  carrier := D.levelCutSet r s t d
  one_mem' := hne
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    rw [D.mem_levelCutSet] at hg₁ hg₂ ⊢
    obtain ⟨k₁, hd₁, _, hp₁, hn₁, hg₁_neg⟩ := hg₁
    obtain ⟨k₂, hd₂, _, hp₂, hn₂, hg₂_neg⟩ := hg₂
    set k := min k₁ k₂
    have hm₁ := hmono g₁ k k₁ (min_le_left k₁ k₂)
    have hm₂ := hmono g₂ k k₂ (min_le_right k₁ k₂)
    have hp : r ≤ D.posCount (g₁ * g₂) k :=
      (le_min (hp₁.trans hm₁.1) (hp₂.trans hm₂.1)).trans (hD g₁ g₂ k).1
    have hn : s ≤ D.neuCount (g₁ * g₂) k :=
      (le_min (hn₁.trans hm₁.2.1) (hn₂.trans hm₂.2.1)).trans (hD g₁ g₂ k).2.2.1
    have hgneg : D.negCount (g₁ * g₂) k ≤ t :=
      (hD g₁ g₂ k).2.2.2.2.1.trans (max_le (hm₁.2.2.trans hg₁_neg) (hm₂.2.2.trans hg₂_neg))
    have hklen : k < D.countLen (g₁ * g₂) := by
      by_contra hlen
      push Not at hlen
      rcases hr with hr | hs
      · have h0 := D.posCount_eq_zero_of_countLen_le hlen
        linarith
      · have h0 := D.neuCount_eq_zero_of_countLen_le hlen
        linarith
    exact ⟨k, by omega, hklen, hp, hn, hgneg⟩
  inv_mem' {g} hg := by
    rw [D.mem_levelCutSet] at hg ⊢
    obtain ⟨k, hd, _, hp, hn, hg_neg⟩ := hg
    have hp' : r ≤ D.posCount g⁻¹ k := by simpa [hD.posCount_inv g k] using hp
    have hn' : s ≤ D.neuCount g⁻¹ k := by simpa [hD.neuCount_inv g k] using hn
    have hgneg' : D.negCount g⁻¹ k ≤ t := by simpa [hD.negCount_inv g k] using hg_neg
    have hklen : k < D.countLen g⁻¹ := by
      by_contra hlen
      push Not at hlen
      rcases hr with hr | hs
      · have h0 := D.posCount_eq_zero_of_countLen_le hlen
        linarith
      · have h0 := D.neuCount_eq_zero_of_countLen_le hlen
        linarith
    exact ⟨k, hd, hklen, hp', hn', hgneg'⟩

/-- Membership characterization for `PictureFuzzyMultiset.levelCutSubgroup`. -/
@[simp, grind =]
theorem PictureFuzzyMultiset.mem_levelCutSubgroup (D : PictureFuzzyMultiset C)
    (hD : IsPictureFuzzyMultigroup D) (r s t : ℝ) (d : ℕ)
    (hr : 0 < r ∨ 0 < s)
    (hmono : ∀ g : C, ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ →
      D.posCount g k₂ ≤ D.posCount g k₁ ∧
      D.neuCount g k₂ ≤ D.neuCount g k₁ ∧
      D.negCount g k₁ ≤ D.negCount g k₂)
    (hne : 1 ∈ D.levelCutSet r s t d) (c : C) :
    c ∈ D.levelCutSubgroup hD r s t d hr hmono hne ↔ c ∈ D.levelCutSet r s t d :=
  Iff.rfl

/-- Carrier coercion of `PictureFuzzyMultiset.levelCutSubgroup`. -/
@[simp]
theorem PictureFuzzyMultiset.coe_levelCutSubgroup (D : PictureFuzzyMultiset C)
    (hD : IsPictureFuzzyMultigroup D) (r s t : ℝ) (d : ℕ)
    (hr : 0 < r ∨ 0 < s)
    (hmono : ∀ g : C, ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ →
      D.posCount g k₂ ≤ D.posCount g k₁ ∧
      D.neuCount g k₂ ≤ D.neuCount g k₁ ∧
      D.negCount g k₁ ≤ D.negCount g k₂)
    (hne : 1 ∈ D.levelCutSet r s t d) :
    ((D.levelCutSubgroup hD r s t d hr hmono hne : Subgroup C) : Set C) =
      D.levelCutSet r s t d :=
  Set.ext fun c ↦ D.mem_levelCutSubgroup hD r s t d hr hmono hne c

/-- **Theorem 3.5 (universal `(d, r, s, t)`-cut subgroup)** (`PFMG.tex:454–460`):
for a picture fuzzy multigroup `D` of uniform count length `L₀` with `1 ∈ D.uniformCutSet r s t d`,
the universal cut set `D.uniformCutSet r s t d` is a subgroup of `C`. -/
def PictureFuzzyMultiset.uniformCutSubgroup (D : PictureFuzzyMultiset C)
    (hD : IsPictureFuzzyMultigroup D) (r s t : ℝ) (d : ℕ)
    {L₀ : ℕ} (hunif : ∀ g : C, D.countLen g = L₀)
    (hne : 1 ∈ D.uniformCutSet r s t d) : Subgroup C where
  carrier := D.uniformCutSet r s t d
  one_mem' := hne
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    rw [D.mem_uniformCutSet] at hg₁ hg₂ ⊢
    refine ⟨?_, fun k hd hk ↦ ?_⟩
    · rw [hunif (g₁ * g₂)]
      rw [hunif g₁] at hg₁
      exact hg₁.1
    · have hk₁ : k < D.countLen g₁ := by rw [hunif g₁]; rw [hunif (g₁ * g₂)] at hk; exact hk
      have hk₂ : k < D.countLen g₂ := by rw [hunif g₂]; rw [hunif (g₁ * g₂)] at hk; exact hk
      have h₁ := hg₁.2 k hd hk₁
      have h₂ := hg₂.2 k hd hk₂
      exact ⟨(le_min h₁.1 h₂.1).trans (hD g₁ g₂ k).1,
        (le_min h₁.2.1 h₂.2.1).trans (hD g₁ g₂ k).2.2.1,
        (hD g₁ g₂ k).2.2.2.2.1.trans (max_le h₁.2.2 h₂.2.2)⟩
  inv_mem' {g} hg := by
    rw [D.mem_uniformCutSet] at hg ⊢
    refine ⟨?_, fun k hd hk ↦ ?_⟩
    · rw [hunif g⁻¹]
      rw [hunif g] at hg
      exact hg.1
    · have hk' : k < D.countLen g := by rw [hunif g]; rw [hunif g⁻¹] at hk; exact hk
      have h := hg.2 k hd hk'
      rw [hD.posCount_inv g k, hD.neuCount_inv g k, hD.negCount_inv g k]
      exact h

/-- Membership characterization for `PictureFuzzyMultiset.uniformCutSubgroup`. -/
@[simp, grind =]
theorem PictureFuzzyMultiset.mem_uniformCutSubgroup (D : PictureFuzzyMultiset C)
    (hD : IsPictureFuzzyMultigroup D) (r s t : ℝ) (d : ℕ)
    {L₀ : ℕ} (hunif : ∀ g : C, D.countLen g = L₀)
    (hne : 1 ∈ D.uniformCutSet r s t d) (c : C) :
    c ∈ D.uniformCutSubgroup hD r s t d hunif hne ↔ c ∈ D.uniformCutSet r s t d :=
  Iff.rfl

/-- Carrier coercion of `PictureFuzzyMultiset.uniformCutSubgroup`. -/
@[simp]
theorem PictureFuzzyMultiset.coe_uniformCutSubgroup (D : PictureFuzzyMultiset C)
    (hD : IsPictureFuzzyMultigroup D) (r s t : ℝ) (d : ℕ)
    {L₀ : ℕ} (hunif : ∀ g : C, D.countLen g = L₀)
    (hne : 1 ∈ D.uniformCutSet r s t d) :
    ((D.uniformCutSubgroup hD r s t d hunif hne : Subgroup C) : Set C) =
      D.uniformCutSet r s t d :=
  Set.ext fun c ↦ D.mem_uniformCutSubgroup hD r s t d hunif hne c

/-- The identity-level core `D*` of `D : PictureFuzzyMultiset C` (Definition 3.5 of
`PFMG.tex:462–464`), consisting of all elements whose positive, neutral, and negative count
sequences match those of `1 : C` at every index `k : ℕ`. -/
def PictureFuzzyMultiset.coreSet (D : PictureFuzzyMultiset C) : Set C :=
  {g : C | ∀ k : ℕ, D.posCount g k = D.posCount 1 k ∧
    D.neuCount g k = D.neuCount 1 k ∧ D.negCount g k = D.negCount 1 k}

/-- Membership characterization for `PictureFuzzyMultiset.coreSet`. -/
@[simp, grind =]
theorem PictureFuzzyMultiset.mem_coreSet (D : PictureFuzzyMultiset C) (g : C) :
    g ∈ D.coreSet ↔ ∀ k : ℕ, D.posCount g k = D.posCount 1 k ∧
      D.neuCount g k = D.neuCount 1 k ∧ D.negCount g k = D.negCount 1 k :=
  Iff.rfl

/-- **Theorem 3.6** (`PFMG.tex:466–497`): for any picture fuzzy multigroup `D`, the core `D*`
(`D.coreSet`) is a subgroup of `C`. -/
def PictureFuzzyMultiset.coreSubgroup (D : PictureFuzzyMultiset C)
    (hD : IsPictureFuzzyMultigroup D) : Subgroup C where
  carrier := D.coreSet
  one_mem' _ := ⟨rfl, rfl, rfl⟩
  mul_mem' {g₁ g₂} hg₁ hg₂ k := by
    rw [D.mem_coreSet] at hg₁ hg₂
    refine ⟨?_, ?_, ?_⟩
    · apply le_antisymm (hD.posCount_le_one (g₁ * g₂) k)
      have h := (hD g₁ g₂ k).1
      rw [(hg₁ k).1, (hg₂ k).1, min_self] at h
      exact h
    · apply le_antisymm (hD.neuCount_le_one (g₁ * g₂) k)
      have h := (hD g₁ g₂ k).2.2.1
      rw [(hg₁ k).2.1, (hg₂ k).2.1, min_self] at h
      exact h
    · apply le_antisymm _ (hD.one_le_negCount (g₁ * g₂) k)
      have h := (hD g₁ g₂ k).2.2.2.2.1
      rw [(hg₁ k).2.2, (hg₂ k).2.2, max_self] at h
      exact h
  inv_mem' {g} hg k := by
    rw [D.mem_coreSet] at hg
    rw [hD.posCount_inv g k, hD.neuCount_inv g k, hD.negCount_inv g k]
    exact hg k

/-- Membership characterization for `PictureFuzzyMultiset.coreSubgroup`. -/
@[simp, grind =]
theorem PictureFuzzyMultiset.mem_coreSubgroup (D : PictureFuzzyMultiset C)
    (hD : IsPictureFuzzyMultigroup D) (g : C) :
    g ∈ D.coreSubgroup hD ↔ g ∈ D.coreSet :=
  Iff.rfl

/-- Carrier coercion of `PictureFuzzyMultiset.coreSubgroup`. -/
@[simp]
theorem PictureFuzzyMultiset.coe_coreSubgroup (D : PictureFuzzyMultiset C)
    (hD : IsPictureFuzzyMultigroup D) :
    ((D.coreSubgroup hD : Subgroup C) : Set C) = D.coreSet :=
  Set.ext fun g ↦ D.mem_coreSubgroup hD g

end LevelCutsAndCore

section NonAbelianWitness

/-- Two-level picture fuzzy multigroup induced by a crisp subgroup `H ≤ G` and pairs of count
sequences `(pos₁, neu₁, neg₁)` on `H` and `(pos₀, neu₀, neg₀)` off `H` of common length `L`
satisfying `pos₀[k] ≤ pos₁[k]`, `neu₀[k] ≤ neu₁[k]`, and `neg₁[k] ≤ neg₀[k]` at every index. -/
noncomputable def PictureFuzzyMultigroup.ofSubgroup {G : Type*} [Group G]
    (H : Subgroup G) (L : ℕ)
    (pos₁ neu₁ neg₁ pos₀ neu₀ neg₀ : List unitInterval)
    (hpos₁ : pos₁.length = L) (hneu₁ : neu₁.length = L) (hneg₁ : neg₁.length = L)
    (hpos₀ : pos₀.length = L) (hneu₀ : neu₀.length = L) (hneg₀ : neg₀.length = L)
    (hp : ∀ (k : ℕ) (hk : k < L),
      (pos₀[k]'(hpos₀.symm ▸ hk) : ℝ) ≤ (pos₁[k]'(hpos₁.symm ▸ hk) : ℝ))
    (hn : ∀ (k : ℕ) (hk : k < L),
      (neu₀[k]'(hneu₀.symm ▸ hk) : ℝ) ≤ (neu₁[k]'(hneu₁.symm ▸ hk) : ℝ))
    (hg : ∀ (k : ℕ) (hk : k < L),
      (neg₁[k]'(hneg₁.symm ▸ hk) : ℝ) ≤ (neg₀[k]'(hneg₀.symm ▸ hk) : ℝ)) :
    PictureFuzzyMultigroup G where
  pos x := by classical exact if x ∈ H then pos₁ else pos₀
  neu x := by classical exact if x ∈ H then neu₁ else neu₀
  neg x := by classical exact if x ∈ H then neg₁ else neg₀
  pos_length_eq x := by classical split_ifs <;> simp [hpos₁, hneu₁, hpos₀, hneu₀]
  neg_length_eq x := by classical split_ifs <;> simp [hneg₁, hneu₁, hneg₀, hneu₀]
  bound := L
  neu_length_le x := by classical split_ifs <;> simp [hneu₁, hneu₀]
  isPictureFuzzyMultigroup' := by
    classical
    intro g₁ g₂ k
    have hpos_len : ∀ x : G, (if x ∈ H then pos₁ else pos₀).length = L := by
      intro x; split_ifs <;> simp [hpos₁, hpos₀]
    have hneu_len : ∀ x : G, (if x ∈ H then neu₁ else neu₀).length = L := by
      intro x; split_ifs <;> simp [hneu₁, hneu₀]
    have hneg_len : ∀ x : G, (if x ∈ H then neg₁ else neg₀).length = L := by
      intro x; split_ifs <;> simp [hneg₁, hneg₀]
    by_cases hk : k < L
    · have hp_rel : ∀ x : G,
          (if hk' : k < (if x ∈ H then pos₁ else pos₀).length then
            ((if x ∈ H then pos₁ else pos₀)[k] : ℝ) else 0) =
            if x ∈ H then (pos₁[k]'(hpos₁.symm ▸ hk) : ℝ)
            else (pos₀[k]'(hpos₀.symm ▸ hk) : ℝ) := by
        intro x; by_cases hx : x ∈ H <;> simp [hx, hpos₁, hpos₀, hk]
      have hn_rel : ∀ x : G,
          (if hk' : k < (if x ∈ H then neu₁ else neu₀).length then
            ((if x ∈ H then neu₁ else neu₀)[k] : ℝ) else 0) =
            if x ∈ H then (neu₁[k]'(hneu₁.symm ▸ hk) : ℝ)
            else (neu₀[k]'(hneu₀.symm ▸ hk) : ℝ) := by
        intro x; by_cases hx : x ∈ H <;> simp [hx, hneu₁, hneu₀, hk]
      have hg_rel : ∀ x : G,
          (if hk' : k < (if x ∈ H then neg₁ else neg₀).length then
            ((if x ∈ H then neg₁ else neg₀)[k] : ℝ) else 0) =
            if x ∈ H then (neg₁[k]'(hneg₁.symm ▸ hk) : ℝ)
            else (neg₀[k]'(hneg₀.symm ▸ hk) : ℝ) := by
        intro x; by_cases hx : x ∈ H <;> simp [hx, hneg₁, hneg₀, hk]
      simp only [PictureFuzzyMultiset.posCount_def, PictureFuzzyMultiset.neuCount_def,
        PictureFuzzyMultiset.negCount_def, hp_rel, hn_rel, hg_rel]
      by_cases hg₁ : g₁ ∈ H
      · have hg₁_inv : g₁⁻¹ ∈ H := H.inv_mem hg₁
        by_cases hg₂ : g₂ ∈ H
        · simp [hg₁, hg₂, hg₁_inv, H.mul_mem hg₁ hg₂]
        · have hg₁₂ : g₁ * g₂ ∉ H := fun h ↦ hg₂ (by simpa using H.mul_mem hg₁_inv h)
          simp [hg₁, hg₂, hg₁_inv, hg₁₂, hp k hk, hn k hk, hg k hk]
      · have hg₁_inv : g₁⁻¹ ∉ H := fun h ↦ hg₁ (inv_inv g₁ ▸ H.inv_mem h)
        by_cases hg₂ : g₂ ∈ H
        · have hg₁₂ : g₁ * g₂ ∉ H := fun h ↦ hg₁ (by simpa using H.mul_mem h (H.inv_mem hg₂))
          simp [hg₁, hg₂, hg₁_inv, hg₁₂, hp k hk, hn k hk, hg k hk]
        · by_cases hg₁₂ : g₁ * g₂ ∈ H <;>
            simp [hg₁, hg₂, hg₁_inv, hg₁₂, hp k hk, hn k hk, hg k hk]
    · simp only [PictureFuzzyMultiset.posCount_def, PictureFuzzyMultiset.neuCount_def,
        PictureFuzzyMultiset.negCount_def]
      have hp0 : ∀ x : G, ¬ k < (if x ∈ H then pos₁ else pos₀).length := by
        intro x; rw [hpos_len]; exact hk
      have hn0 : ∀ x : G, ¬ k < (if x ∈ H then neu₁ else neu₀).length := by
        intro x; rw [hneu_len]; exact hk
      have hg0 : ∀ x : G, ¬ k < (if x ∈ H then neg₁ else neg₀).length := by
        intro x; rw [hneg_len]; exact hk
      simp [hp0, hn0, hg0]

/-- Concrete non-abelian picture fuzzy multigroup on `Equiv.Perm (Fin 3)` induced by
`alternatingGroup (Fin 3)`, with count length `2` everywhere, grades `([1/2, 3/8], [1/4, 3/16],
[1/8, 3/16])` on even permutations, and grades `([1/4, 1/8], [1/8, 1/16], [1/4, 5/16])` on odd
permutations. -/
noncomputable def PictureFuzzyMultigroup.permFinThreeWitness :
    PictureFuzzyMultigroup (Equiv.Perm (Fin 3)) :=
  PictureFuzzyMultigroup.ofSubgroup (alternatingGroup (Fin 3)) 2
    [⟨1 / 2, by norm_num, by norm_num⟩, ⟨3 / 8, by norm_num, by norm_num⟩]
    [⟨1 / 4, by norm_num, by norm_num⟩, ⟨3 / 16, by norm_num, by norm_num⟩]
    [⟨1 / 8, by norm_num, by norm_num⟩, ⟨3 / 16, by norm_num, by norm_num⟩]
    [⟨1 / 4, by norm_num, by norm_num⟩, ⟨1 / 8, by norm_num, by norm_num⟩]
    [⟨1 / 8, by norm_num, by norm_num⟩, ⟨1 / 16, by norm_num, by norm_num⟩]
    [⟨1 / 4, by norm_num, by norm_num⟩, ⟨5 / 16, by norm_num, by norm_num⟩]
    rfl rfl rfl rfl rfl rfl
    (fun k hk ↦ by rcases k with _ | _ | k <;> [norm_num; norm_num; omega])
    (fun k hk ↦ by rcases k with _ | _ | k <;> [norm_num; norm_num; omega])
    (fun k hk ↦ by rcases k with _ | _ | k <;> [norm_num; norm_num; omega])

/-- Every permutation in `Equiv.Perm (Fin 3)` has count length `2` in `permFinThreeWitness`. -/
theorem PictureFuzzyMultigroup.permFinThreeWitness_countLen (x : Equiv.Perm (Fin 3)) :
    PictureFuzzyMultigroup.permFinThreeWitness.toPictureFuzzyMultiset.countLen x = 2 := by
  classical
  rw [PictureFuzzyMultiset.countLen_def]
  simp only [PictureFuzzyMultigroup.permFinThreeWitness, PictureFuzzyMultigroup.ofSubgroup]
  split_ifs <;> rfl

/-- Every permutation in `Equiv.Perm (Fin 3)` has strictly positive positive, neutral, negative,
and refusal membership grades at every entry `k < 2` of `permFinThreeWitness`. -/
theorem PictureFuzzyMultigroup.permFinThreeWitness_strict_grades
    (x : Equiv.Perm (Fin 3)) {k : ℕ} (hk : k < 2) :
    0 < PictureFuzzyMultigroup.permFinThreeWitness.toPictureFuzzyMultiset.posCount x k ∧
    0 < PictureFuzzyMultigroup.permFinThreeWitness.toPictureFuzzyMultiset.neuCount x k ∧
    0 < PictureFuzzyMultigroup.permFinThreeWitness.toPictureFuzzyMultiset.negCount x k ∧
    0 < 1 - (PictureFuzzyMultigroup.permFinThreeWitness.toPictureFuzzyMultiset.posCount x k +
      PictureFuzzyMultigroup.permFinThreeWitness.toPictureFuzzyMultiset.neuCount x k +
      PictureFuzzyMultigroup.permFinThreeWitness.toPictureFuzzyMultiset.negCount x k) := by
  classical
  simp only [PictureFuzzyMultiset.posCount_def, PictureFuzzyMultiset.neuCount_def,
    PictureFuzzyMultiset.negCount_def, PictureFuzzyMultigroup.permFinThreeWitness,
    PictureFuzzyMultigroup.ofSubgroup]
  by_cases hx : x ∈ alternatingGroup (Fin 3)
  · simp only [hx, ↓reduceIte]
    rcases k with _ | _ | k <;> [norm_num; norm_num; omega]
  · simp only [hx, ↓reduceIte]
    rcases k with _ | _ | k <;> [norm_num; norm_num; omega]

/-- The core subgroup (`D*`, Theorem 3.6) of `permFinThreeWitness` is `alternatingGroup (Fin 3)`. -/
theorem PictureFuzzyMultigroup.permFinThreeWitness_coreSubgroup :
    PictureFuzzyMultigroup.permFinThreeWitness.toPictureFuzzyMultiset.coreSubgroup
      PictureFuzzyMultigroup.permFinThreeWitness.isPictureFuzzyMultigroup =
      alternatingGroup (Fin 3) := by
  classical
  ext x
  simp only [PictureFuzzyMultiset.mem_coreSubgroup, PictureFuzzyMultiset.mem_coreSet]
  constructor
  · intro hx
    by_contra hx_notMem
    have h0 := (hx 0).1
    have h1 : (1 : Equiv.Perm (Fin 3)) ∈ alternatingGroup (Fin 3) := one_mem _
    simp only [PictureFuzzyMultiset.posCount_def, PictureFuzzyMultigroup.permFinThreeWitness,
      PictureFuzzyMultigroup.ofSubgroup, hx_notMem, h1, ↓reduceIte] at h0
    norm_num at h0
  · intro hx k
    have h1 : (1 : Equiv.Perm (Fin 3)) ∈ alternatingGroup (Fin 3) := one_mem _
    simp only [PictureFuzzyMultiset.posCount_def, PictureFuzzyMultiset.neuCount_def,
      PictureFuzzyMultiset.negCount_def, PictureFuzzyMultigroup.permFinThreeWitness,
      PictureFuzzyMultigroup.ofSubgroup, hx, h1, ↓reduceIte, and_self]

end NonAbelianWitness

end Papers.arxiv_2607_06580
