module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, Qinghong Zhao, "Gap spectra and
   densities of slow Fibonacci walks", arXiv:2608.19886, https://arxiv.org/abs/2608.19886.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19886.ExceptionalConfigs
public import Papers.arxiv_2608_19886.GapBlocks

/-!
# Small Gap Spectra and Disproof of Spectrum Symmetry

First and second gap spectra (`D₁ = U₁ = Γ₁`, `D₂ = U₂ = Γ₂`), gap restrictions
(`eq:gap-restrictions`), gap words `w_D(g)` and `w_U(g)`, arithmetic reduction
(`lem:arithmetic-reduction`), word obstructions (`lem:word-obstructions`), 3rd and 4th gap
spectra (`thm:small-spectra`), and the disproof of spectrum symmetry (`conj:spectrum-symmetry`)
from Sections 1 and 3 of Yaping Mao and Qinghong Zhao, *Gap spectra and densities of slow
Fibonacci walks* (`Manuscript.tex`, `arXiv:2608.19886`). All proofs
use standard Lean axioms only.

## Source correspondence

* `Manuscript.tex` (`arXiv:2608.19886`), Sections 1 & 3: `downSpectrum_one_eq`..`upSpectrum_two_eq`,
  `GapRestrictions`, `consecutiveGapVector`, `gapWordPred`, `ContainsP1`–`ContainsP6`,
  `arithmetic_reduction_{three,four}`, `word_obstructions_*`, `downSpectrum_{three,four}_eq`,
  `upSpectrum_{three,four}_eq`, `downOccurrences_four_nine`, `upOccurrences_four_nine`,
  `thm_small_spectra`, `not_spectrum_symmetry_conjecture`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_19886

open Set

/-! ### 1. First and second gap-spectrum equalities -/

/-- Chung–Graham–Spiro first down gap spectrum `D₁ = Γ₁ = {1, 2, 3, 5}`. -/
theorem downSpectrum_one_eq : downSpectrum 1 = Gamma1 :=
  Set.Subset.antisymm (Gamma1_def ▸ downSpectrum_one_subset)
    (gamma1_subset_inter.trans Set.inter_subset_left)
/-- Chung–Graham–Spiro first up gap spectrum `U₁ = Γ₁ = {1, 2, 3, 5}`. -/
theorem upSpectrum_one_eq : upSpectrum 1 = Gamma1 :=
  Set.Subset.antisymm (Gamma1_def ▸ upSpectrum_one_subset)
    (gamma1_subset_inter.trans Set.inter_subset_right)
/-- Chung–Graham–Spiro second down gap spectrum `D₂ = Γ₂ = {2, 3, 4, 5, 6, 8, 10}`. -/
theorem downSpectrum_two_eq : downSpectrum 2 = Gamma2 :=
  Set.Subset.antisymm (Gamma2_def ▸ downSpectrum_two_subset)
    (gamma2_subset_inter.trans Set.inter_subset_left)
/-- Chung–Graham–Spiro second up gap spectrum `U₂ = Γ₂ = {2, 3, 4, 5, 6, 8, 10}`. -/
theorem upSpectrum_two_eq : upSpectrum 2 = Gamma2 :=
  Set.Subset.antisymm (Gamma2_def ▸ upSpectrum_two_subset)
    (gamma2_subset_inter.trans Set.inter_subset_right)

/-! ### 2. Gap restrictions, consecutive gap vectors, and gap words -/

/-- Gap restrictions on `g`: every entry lies in `Γ₁` and every adjacent pair sum in `Γ₂`. -/
def GapRestrictions (g : List ℕ) : Prop :=
  (∀ x ∈ g, x ∈ Gamma1) ∧ ∀ (i : ℕ) (hi : i + 1 < g.length), g[i] + g[i + 1] ∈ Gamma2
theorem gapRestrictions_def (g : List ℕ) :
    GapRestrictions g ↔ (∀ x ∈ g, x ∈ Gamma1) ∧
      ∀ (i : ℕ) (hi : i + 1 < g.length), g[i] + g[i + 1] ∈ Gamma2 := by rfl
/-- Expanded characterization of `GapRestrictions`. -/
@[simp] theorem gapRestrictions_iff (g : List ℕ) :
    GapRestrictions g ↔
      (∀ x ∈ g, x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 5) ∧
      ∀ (i : ℕ) (hi : i + 1 < g.length),
        g[i] + g[i + 1] = 2 ∨ g[i] + g[i + 1] = 3 ∨ g[i] + g[i + 1] = 4 ∨ g[i] + g[i + 1] = 5 ∨
        g[i] + g[i + 1] = 6 ∨ g[i] + g[i + 1] = 8 ∨ g[i] + g[i + 1] = 10 := by
  simp only [gapRestrictions_def, mem_Gamma1_iff, mem_Gamma2_iff]
/-- For `a, b ∈ Γ₁`, `a + b ∈ Γ₂` iff `(a, b)` is neither `(2, 5)` nor `(5, 2)`. -/
theorem gapRestrictions_pair_iff {a b : ℕ} (ha : a ∈ Gamma1) (hb : b ∈ Gamma1) :
    a + b ∈ Gamma2 ↔ (a, b) ≠ (2, 5) ∧ (a, b) ≠ (5, 2) := by
  simp only [mem_Gamma1_iff, mem_Gamma2_iff, ne_eq, Prod.mk.injEq] at ha hb ⊢
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> omega

/-- The vector of `ℓ` consecutive first gaps of `E ⊆ ℕ` starting at `Nat.nth (· ∈ E) k`. -/
noncomputable def consecutiveGapVector (E : Set ℕ) (k ℓ : ℕ) : List ℕ :=
  List.ofFn fun i : Fin ℓ ↦ Nat.nth (· ∈ E) (k + i.1 + 1) - Nat.nth (· ∈ E) (k + i.1)
theorem consecutiveGapVector_def (E : Set ℕ) (k ℓ : ℕ) :
    consecutiveGapVector E k ℓ = List.ofFn
      (fun i : Fin ℓ ↦ Nat.nth (· ∈ E) (k + i.1 + 1) - Nat.nth (· ∈ E) (k + i.1)) := by rfl
@[simp] theorem consecutiveGapVector_length (E : Set ℕ) (k ℓ : ℕ) :
    (consecutiveGapVector E k ℓ).length = ℓ := by rw [consecutiveGapVector_def, List.length_ofFn]
@[simp] theorem consecutiveGapVector_getElem (E : Set ℕ) (k ℓ i : ℕ)
    (hi : i < (consecutiveGapVector E k ℓ).length) :
    (consecutiveGapVector E k ℓ)[i] = Nat.nth (· ∈ E) (k + i + 1) - Nat.nth (· ∈ E) (k + i) := by
  simp [consecutiveGapVector_def]

private lemma nth_mono_le {E : Set ℕ} (hE : E.Infinite) {a b : ℕ} (hab : a ≤ b) :
    Nat.nth (· ∈ E) a ≤ Nat.nth (· ∈ E) b := (Nat.nth_strictMono hE).monotone hab

/-- Telescoping sum of a consecutive gap vector for an infinite set `E ⊆ ℕ`. -/
theorem consecutiveGapVector_sum {E : Set ℕ} (hE : E.Infinite) (k ℓ : ℕ) :
    (consecutiveGapVector E k ℓ).sum = Nat.nth (· ∈ E) (k + ℓ) - Nat.nth (· ∈ E) k := by
  induction ℓ with
  | zero => simp [consecutiveGapVector_def]
  | succ ℓ ih =>
    have hcons : consecutiveGapVector E k (ℓ + 1) = consecutiveGapVector E k ℓ ++
        [Nat.nth (· ∈ E) (k + ℓ + 1) - Nat.nth (· ∈ E) (k + ℓ)] := by
      refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
      rw [consecutiveGapVector_length] at hi1; rw [consecutiveGapVector_getElem]
      by_cases hil : i < ℓ
      · rw [List.getElem_append_left (by simpa using hil), consecutiveGapVector_getElem]
      · have hi_eq : i = ℓ := by omega
        subst hi_eq; rw [List.getElem_append_right (by simp)]; simp
    have h1 := nth_mono_le hE (show k ≤ k + ℓ by omega)
    have h2 := nth_mono_le hE (show k + ℓ ≤ k + ℓ + 1 by omega)
    rw [hcons, List.sum_append, List.sum_singleton, ih, show k + (ℓ + 1) = k + ℓ + 1 by omega]
    omega

/-- Prefix of a consecutive gap vector. -/
theorem consecutiveGapVector_take (E : Set ℕ) (k ℓ r : ℕ) (hr : r ≤ ℓ) :
    (consecutiveGapVector E k ℓ).take r = consecutiveGapVector E k r :=
  List.ext_getElem (by simp [hr]) fun _ _ _ ↦ by
    rw [List.getElem_take, consecutiveGapVector_getElem, consecutiveGapVector_getElem]
/-- Suffix of a consecutive gap vector. -/
theorem consecutiveGapVector_drop (E : Set ℕ) (k ℓ r : ℕ) :
    (consecutiveGapVector E k ℓ).drop r = consecutiveGapVector E (k + r) (ℓ - r) :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by
    rw [List.getElem_drop, consecutiveGapVector_getElem, consecutiveGapVector_getElem]
    simp only [Nat.add_assoc]

private lemma consecutiveGapVector_mem_gapSpectrum {E : Set ℕ} (hE : E.Infinite) (k ℓ : ℕ)
    (hℓ : 1 ≤ ℓ) : (consecutiveGapVector E k ℓ).sum ∈ gapSpectrum E ℓ := by
  rw [consecutiveGapVector_sum hE, gapSpectrum_def]; exact ⟨hℓ, k, fun hf ↦ absurd hf hE, rfl⟩

private lemma gapRestrictions_consecutiveGapVector {E : Set ℕ} (hE : E.Infinite)
    (h1 : gapSpectrum E 1 = Gamma1) (h2 : gapSpectrum E 2 = Gamma2) (k ℓ : ℕ) :
    GapRestrictions (consecutiveGapVector E k ℓ) := by
  rw [gapRestrictions_def]; refine ⟨fun x hx ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [consecutiveGapVector_getElem, ← h1, gapSpectrum_def]
    exact ⟨le_rfl, k + i, fun hf ↦ absurd hf hE, rfl⟩
  · rw [consecutiveGapVector_length] at hi
    rw [consecutiveGapVector_getElem, consecutiveGapVector_getElem, ← h2, gapSpectrum_def]
    have ha := nth_mono_le hE (show k + i ≤ k + i + 1 by omega)
    have hb := nth_mono_le hE (show k + i + 1 ≤ k + i + 2 by omega)
    refine ⟨by decide, k + i, fun hf ↦ absurd hf hE, ?_⟩
    rw [show k + (i + 1) + 1 = k + i + 2 by omega, show k + (i + 1) = k + i + 1 by omega]; omega

/-- Every consecutive gap vector of `downSet` satisfies `GapRestrictions`. -/
theorem gapRestrictions_consecutiveGapVector_downSet (k ℓ : ℕ) :
    GapRestrictions (consecutiveGapVector downSet k ℓ) :=
  gapRestrictions_consecutiveGapVector downSet_infinite
    (downSpectrum_def 1 ▸ downSpectrum_one_eq) (downSpectrum_def 2 ▸ downSpectrum_two_eq) k ℓ
/-- Every consecutive gap vector of `upSet` satisfies `GapRestrictions`. -/
theorem gapRestrictions_consecutiveGapVector_upSet (k ℓ : ℕ) :
    GapRestrictions (consecutiveGapVector upSet k ℓ) :=
  gapRestrictions_consecutiveGapVector upSet_infinite
    (upSpectrum_def 1 ▸ upSpectrum_one_eq) (upSpectrum_def 2 ▸ upSpectrum_two_eq) k ℓ

/-- Boolean test whether `j` is a partial sum of `g`. -/
def isPartialSum (g : List ℕ) (j : ℕ) : Bool :=
  (List.range (g.length + 1)).any fun r ↦ (g.take r).sum == j
theorem isPartialSum_def (g : List ℕ) (j : ℕ) :
    isPartialSum g j = (List.range (g.length + 1)).any (fun r ↦ (g.take r).sum == j) := by rfl
@[simp] theorem isPartialSum_eq_true_iff (g : List ℕ) (j : ℕ) :
    isPartialSum g j = true ↔ ∃ r ≤ g.length, (g.take r).sum = j := by simp [isPartialSum_def]

/-- Letter predicate for `w_D(g)` (`isDown = true`) and `w_U(g)` (`isDown = false`):
returns `true` for `D` and `false` for `U` at positions `0 ≤ j ≤ g.sum`. -/
def gapWordPred (g : List ℕ) (isDown : Bool) (j : ℕ) : Bool :=
  if isDown then isPartialSum g j else !isPartialSum g j
theorem gapWordPred_def (g : List ℕ) (isDown : Bool) (j : ℕ) :
    gapWordPred g isDown j = if isDown then isPartialSum g j else !isPartialSum g j := by rfl
@[simp] theorem gapWordPred_true (g : List ℕ) (j : ℕ) :
    gapWordPred g true j = isPartialSum g j := by rfl
@[simp] theorem gapWordPred_false (g : List ℕ) (j : ℕ) :
    gapWordPred g false j = !isPartialSum g j := by rfl

/-- Containment of `P₁ = (D₀, U₅, U₈)` at shift `q` in `w_X(g)`. -/
def ContainsP1 (g : List ℕ) (isDown : Bool) (q : ℕ) : Prop :=
  q + 8 ≤ g.sum ∧ gapWordPred g isDown q = true ∧
    gapWordPred g isDown (q + 5) = false ∧ gapWordPred g isDown (q + 8) = false
theorem containsP1_def (g : List ℕ) (isDown : Bool) (q : ℕ) :
    ContainsP1 g isDown q ↔ q + 8 ≤ g.sum ∧ gapWordPred g isDown q = true ∧
      gapWordPred g isDown (q + 5) = false ∧ gapWordPred g isDown (q + 8) = false := by rfl
/-- Containment of `P₂ = (U_{-3}, U₀, D₅)` at shift `q ≥ 3` in `w_X(g)`. -/
def ContainsP2 (g : List ℕ) (isDown : Bool) (q : ℕ) : Prop :=
  3 ≤ q ∧ q + 5 ≤ g.sum ∧ gapWordPred g isDown (q - 3) = false ∧
    gapWordPred g isDown q = false ∧ gapWordPred g isDown (q + 5) = true
theorem containsP2_def (g : List ℕ) (isDown : Bool) (q : ℕ) :
    ContainsP2 g isDown q ↔ 3 ≤ q ∧ q + 5 ≤ g.sum ∧ gapWordPred g isDown (q - 3) = false ∧
      gapWordPred g isDown q = false ∧ gapWordPred g isDown (q + 5) = true := by rfl
/-- Containment of `P₃ = (U₀, D₃, D₅)` at shift `q` in `w_X(g)`. -/
def ContainsP3 (g : List ℕ) (isDown : Bool) (q : ℕ) : Prop :=
  q + 5 ≤ g.sum ∧ gapWordPred g isDown q = false ∧
    gapWordPred g isDown (q + 3) = true ∧ gapWordPred g isDown (q + 5) = true
theorem containsP3_def (g : List ℕ) (isDown : Bool) (q : ℕ) :
    ContainsP3 g isDown q ↔ q + 5 ≤ g.sum ∧ gapWordPred g isDown q = false ∧
      gapWordPred g isDown (q + 3) = true ∧ gapWordPred g isDown (q + 5) = true := by rfl
/-- Containment of `P₄ = (D₀, D₃, U₈)` at shift `q` in `w_X(g)`. -/
def ContainsP4 (g : List ℕ) (isDown : Bool) (q : ℕ) : Prop :=
  q + 8 ≤ g.sum ∧ gapWordPred g isDown q = true ∧
    gapWordPred g isDown (q + 3) = true ∧ gapWordPred g isDown (q + 8) = false
theorem containsP4_def (g : List ℕ) (isDown : Bool) (q : ℕ) :
    ContainsP4 g isDown q ↔ q + 8 ≤ g.sum ∧ gapWordPred g isDown q = true ∧
      gapWordPred g isDown (q + 3) = true ∧ gapWordPred g isDown (q + 8) = false := by rfl
/-- Containment of `P₅ = (D₀, U₃, U₁₃)` at shift `q` in `w_X(g)`. -/
def ContainsP5 (g : List ℕ) (isDown : Bool) (q : ℕ) : Prop :=
  q + 13 ≤ g.sum ∧ gapWordPred g isDown q = true ∧
    gapWordPred g isDown (q + 3) = false ∧ gapWordPred g isDown (q + 13) = false
theorem containsP5_def (g : List ℕ) (isDown : Bool) (q : ℕ) :
    ContainsP5 g isDown q ↔ q + 13 ≤ g.sum ∧ gapWordPred g isDown q = true ∧
      gapWordPred g isDown (q + 3) = false ∧ gapWordPred g isDown (q + 13) = false := by rfl
/-- Containment of `P₆ = (U₀, U₂, D₁₃)` at shift `q` in `w_X(g)`. -/
def ContainsP6 (g : List ℕ) (isDown : Bool) (q : ℕ) : Prop :=
  q + 13 ≤ g.sum ∧ gapWordPred g isDown q = false ∧
    gapWordPred g isDown (q + 2) = false ∧ gapWordPred g isDown (q + 13) = true
theorem containsP6_def (g : List ℕ) (isDown : Bool) (q : ℕ) :
    ContainsP6 g isDown q ↔ q + 13 ≤ g.sum ∧ gapWordPred g isDown q = false ∧
      gapWordPred g isDown (q + 2) = false ∧ gapWordPred g isDown (q + 13) = true := by rfl

private lemma isPartialSum_consecutiveGapVector_iff {E : Set ℕ} (hE : E.Infinite) (k ℓ j : ℕ)
    (hj : j ≤ (consecutiveGapVector E k ℓ).sum) :
    isPartialSum (consecutiveGapVector E k ℓ) j = true ↔ Nat.nth (· ∈ E) k + j ∈ E := by
  rw [isPartialSum_eq_true_iff, consecutiveGapVector_length]; rw [consecutiveGapVector_sum hE] at hj
  have hrange : Set.range (Nat.nth (· ∈ E)) = E := Nat.range_nth_of_infinite hE
  constructor
  · rintro ⟨r, hr, hsum⟩
    rw [consecutiveGapVector_take E k ℓ r hr, consecutiveGapVector_sum hE] at hsum
    have hle := nth_mono_le hE (show k ≤ k + r by omega)
    rw [show Nat.nth (· ∈ E) k + j = Nat.nth (· ∈ E) (k + r) by omega]
    exact Nat.nth_mem_of_infinite hE (k + r)
  · intro hmem
    obtain ⟨m, hm⟩ : Nat.nth (· ∈ E) k + j ∈ Set.range (Nat.nth (· ∈ E)) := by rwa [hrange]
    have hkm : k ≤ m :=
      (Nat.nth_le_nth hE).mp (by change Nat.nth (· ∈ E) k ≤ Nat.nth (· ∈ E) m; omega)
    have hle_end := nth_mono_le hE (show k ≤ k + ℓ by omega)
    have hml : m ≤ k + ℓ :=
      (Nat.nth_le_nth hE).mp (by change Nat.nth (· ∈ E) m ≤ Nat.nth (· ∈ E) (k + ℓ); omega)
    refine ⟨m - k, by omega, ?_⟩
    rw [consecutiveGapVector_take E k ℓ (m - k) (by omega), consecutiveGapVector_sum hE,
      show k + (m - k) = m by omega, hm]; omega

private lemma two_le_nth_side (isDown : Bool) (k : ℕ) :
    2 ≤ Nat.nth (· ∈ if isDown then downSet else upSet) k := by
  cases isDown
  · exact (mem_upSet_iff.mp (Nat.nth_mem_of_infinite upSet_infinite k)).1
  · exact (mem_downSet_iff.mp (Nat.nth_mem_of_infinite downSet_infinite k)).1

private lemma gapWordPred_bridge (isDown : Bool) (k ℓ j : ℕ)
    (hj : j ≤ (consecutiveGapVector (if isDown then downSet else upSet) k ℓ).sum) :
    (gapWordPred (consecutiveGapVector (if isDown then downSet else upSet) k ℓ) isDown j = true →
      Nat.nth (· ∈ if isDown then downSet else upSet) k + j ∈ downSet) ∧
    (gapWordPred (consecutiveGapVector (if isDown then downSet else upSet) k ℓ) isDown j = false →
      Nat.nth (· ∈ if isDown then downSet else upSet) k + j ∈ upSet) := by
  have hpart : ∀ x, 2 ≤ x → x ∈ downSet ∨ x ∈ upSet := fun x hx ↦ by
    have : x ∈ downSet ∪ upSet := downSet_union_upSet.symm ▸ hx; exact this
  cases isDown
  · simp only [Bool.false_eq_true, ↓reduceIte] at hj ⊢
    have h2 : 2 ≤ Nat.nth (· ∈ upSet) k :=
      (mem_upSet_iff.mp (Nat.nth_mem_of_infinite upSet_infinite k)).1
    exact ⟨fun h ↦ (hpart _ (by omega)).resolve_right fun hU ↦ by
        have ht := (isPartialSum_consecutiveGapVector_iff upSet_infinite k ℓ j hj).mpr hU
        simp only [gapWordPred_false, ht] at h; exact Bool.noConfusion h,
      fun h ↦ (isPartialSum_consecutiveGapVector_iff upSet_infinite k ℓ j hj).mp
        (by simpa only [gapWordPred_false, Bool.not_eq_false'] using h)⟩
  · simp only [↓reduceIte] at hj ⊢
    have h2 : 2 ≤ Nat.nth (· ∈ downSet) k :=
      (mem_downSet_iff.mp (Nat.nth_mem_of_infinite downSet_infinite k)).1
    exact ⟨fun h ↦ (isPartialSum_consecutiveGapVector_iff downSet_infinite k ℓ j hj).mp h,
      fun h ↦ (hpart _ (by omega)).resolve_left fun hD ↦ by
        have ht := (isPartialSum_consecutiveGapVector_iff downSet_infinite k ℓ j hj).mpr hD
        simp only [gapWordPred_true, ht] at h; exact Bool.noConfusion h⟩

/-- Bridge from `ContainsP1` on a consecutive gap vector to membership in `occP1`. -/
theorem mem_occP1_of_containsP1 (isDown : Bool) {k ℓ q : ℕ}
    (h : ContainsP1 (consecutiveGapVector (if isDown then downSet else upSet) k ℓ) isDown q) :
    Nat.nth (· ∈ if isDown then downSet else upSet) k + q ∈ occP1 := by
  rw [containsP1_def] at h; rw [mem_occP1_iff]; have h2 := two_le_nth_side isDown k
  exact ⟨by omega, (gapWordPred_bridge isDown k ℓ q (by omega)).1 h.2.1,
    Nat.add_assoc .. ▸ (gapWordPred_bridge isDown k ℓ (q + 5) (by omega)).2 h.2.2.1,
    Nat.add_assoc .. ▸ (gapWordPred_bridge isDown k ℓ (q + 8) (by omega)).2 h.2.2.2⟩
/-- Bridge from `ContainsP2` on a consecutive gap vector to membership in `occP2`. -/
theorem mem_occP2_of_containsP2 (isDown : Bool) {k ℓ q : ℕ}
    (h : ContainsP2 (consecutiveGapVector (if isDown then downSet else upSet) k ℓ) isDown q) :
    Nat.nth (· ∈ if isDown then downSet else upSet) k + q ∈ occP2 := by
  rw [containsP2_def] at h; rw [mem_occP2_iff]; have h2 := two_le_nth_side isDown k
  refine ⟨by omega, ?_, (gapWordPred_bridge isDown k ℓ q (by omega)).2 h.2.2.2.1,
    Nat.add_assoc .. ▸ (gapWordPred_bridge isDown k ℓ (q + 5) (by omega)).1 h.2.2.2.2⟩
  rw [show Nat.nth (· ∈ if isDown then downSet else upSet) k + q - 3 =
      Nat.nth (· ∈ if isDown then downSet else upSet) k + (q - 3) by omega]
  exact (gapWordPred_bridge isDown k ℓ (q - 3) (by omega)).2 h.2.2.1
/-- Bridge from `ContainsP3` on a consecutive gap vector to membership in `occP3`. -/
theorem mem_occP3_of_containsP3 (isDown : Bool) {k ℓ q : ℕ}
    (h : ContainsP3 (consecutiveGapVector (if isDown then downSet else upSet) k ℓ) isDown q) :
    Nat.nth (· ∈ if isDown then downSet else upSet) k + q ∈ occP3 := by
  rw [containsP3_def] at h; rw [mem_occP3_iff]; have h2 := two_le_nth_side isDown k
  exact ⟨by omega, (gapWordPred_bridge isDown k ℓ q (by omega)).2 h.2.1,
    Nat.add_assoc .. ▸ (gapWordPred_bridge isDown k ℓ (q + 3) (by omega)).1 h.2.2.1,
    Nat.add_assoc .. ▸ (gapWordPred_bridge isDown k ℓ (q + 5) (by omega)).1 h.2.2.2⟩
/-- Bridge from `ContainsP4` on a consecutive gap vector to membership in `occP4`. -/
theorem mem_occP4_of_containsP4 (isDown : Bool) {k ℓ q : ℕ}
    (h : ContainsP4 (consecutiveGapVector (if isDown then downSet else upSet) k ℓ) isDown q) :
    Nat.nth (· ∈ if isDown then downSet else upSet) k + q ∈ occP4 := by
  rw [containsP4_def] at h; rw [mem_occP4_iff]; have h2 := two_le_nth_side isDown k
  exact ⟨by omega, (gapWordPred_bridge isDown k ℓ q (by omega)).1 h.2.1,
    Nat.add_assoc .. ▸ (gapWordPred_bridge isDown k ℓ (q + 3) (by omega)).1 h.2.2.1,
    Nat.add_assoc .. ▸ (gapWordPred_bridge isDown k ℓ (q + 8) (by omega)).2 h.2.2.2⟩
/-- Bridge from `ContainsP5` on a consecutive gap vector to membership in `occP5`. -/
theorem mem_occP5_of_containsP5 (isDown : Bool) {k ℓ q : ℕ}
    (h : ContainsP5 (consecutiveGapVector (if isDown then downSet else upSet) k ℓ) isDown q) :
    Nat.nth (· ∈ if isDown then downSet else upSet) k + q ∈ occP5 := by
  rw [containsP5_def] at h; rw [mem_occP5_iff]; have h2 := two_le_nth_side isDown k
  exact ⟨by omega, (gapWordPred_bridge isDown k ℓ q (by omega)).1 h.2.1,
    Nat.add_assoc .. ▸ (gapWordPred_bridge isDown k ℓ (q + 3) (by omega)).2 h.2.2.1,
    Nat.add_assoc .. ▸ (gapWordPred_bridge isDown k ℓ (q + 13) (by omega)).2 h.2.2.2⟩
/-- Bridge from `ContainsP6` on a consecutive gap vector to membership in `occP6`. -/
theorem mem_occP6_of_containsP6 (isDown : Bool) {k ℓ q : ℕ}
    (h : ContainsP6 (consecutiveGapVector (if isDown then downSet else upSet) k ℓ) isDown q) :
    Nat.nth (· ∈ if isDown then downSet else upSet) k + q ∈ occP6 := by
  rw [containsP6_def] at h; rw [mem_occP6_iff]; have h2 := two_le_nth_side isDown k
  exact ⟨by omega, (gapWordPred_bridge isDown k ℓ q (by omega)).2 h.2.1,
    Nat.add_assoc .. ▸ (gapWordPred_bridge isDown k ℓ (q + 2) (by omega)).2 h.2.2.1,
    Nat.add_assoc .. ▸ (gapWordPred_bridge isDown k ℓ (q + 13) (by omega)).1 h.2.2.2⟩

/-! ### 3. Arithmetic reduction (`lem:arithmetic-reduction`) -/

private lemma list_eq_three {g : List ℕ} (h : g.length = 3) : ∃ a b c, g = [a, b, c] := by
  rcases g with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at h; exact ⟨a, b, c, rfl⟩

private lemma list_eq_four {g : List ℕ} (h : g.length = 4) : ∃ a b c d, g = [a, b, c, d] := by
  rcases g with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at h; exact ⟨a, b, c, d, rfl⟩

private lemma gapRestrictions_three_unpack {a b c : ℕ} (h : GapRestrictions [a, b, c]) :
    a ∈ Gamma1 ∧ b ∈ Gamma1 ∧ c ∈ Gamma1 ∧ a + b ∈ Gamma2 ∧ b + c ∈ Gamma2 := by
  rw [gapRestrictions_def] at h
  exact ⟨h.1 a (by simp), h.1 b (by simp), h.1 c (by simp), h.2 0 (by simp), h.2 1 (by simp)⟩

private lemma gapRestrictions_four_unpack {a b c d : ℕ} (h : GapRestrictions [a, b, c, d]) :
    a ∈ Gamma1 ∧ b ∈ Gamma1 ∧ c ∈ Gamma1 ∧ d ∈ Gamma1 ∧
      a + b ∈ Gamma2 ∧ b + c ∈ Gamma2 ∧ c + d ∈ Gamma2 := by
  rw [gapRestrictions_def] at h
  exact ⟨h.1 a (by simp), h.1 b (by simp), h.1 c (by simp), h.1 d (by simp),
    h.2 0 (by simp), h.2 1 (by simp), h.2 2 (by simp)⟩

/-- Arithmetic reduction for three consecutive gaps (`lem:arithmetic-reduction`). -/
theorem arithmetic_reduction_three {g : List ℕ} (hlen : g.length = 3)
    (hres : GapRestrictions g) : g.sum ∈ Gamma3 ∪ {9, 15} := by
  obtain ⟨a, b, c, rfl⟩ := list_eq_three hlen
  obtain ⟨ha, hb, hc, hab, hbc⟩ := gapRestrictions_three_unpack hres
  simp only [mem_Gamma1_iff, mem_Gamma2_iff] at ha hb hc hab hbc
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Set.mem_union, mem_Gamma3_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- Arithmetic reduction for four consecutive gaps whose two triples lie in `Γ₃`
(`lem:arithmetic-reduction`). -/
theorem arithmetic_reduction_four {g : List ℕ} (hlen : g.length = 4)
    (hres : GapRestrictions g) (ht1 : (g.take 3).sum ∈ Gamma3) (ht2 : (g.drop 1).sum ∈ Gamma3) :
    g.sum ∈ Gamma4 ∪ {4, 9, 12, 14, 15} := by
  obtain ⟨a, b, c, d, rfl⟩ := list_eq_four hlen
  obtain ⟨ha, hb, hc, hd, hab, hbc, hcd⟩ := gapRestrictions_four_unpack hres
  simp only [List.take, List.drop, List.sum_cons, List.sum_nil, Nat.add_zero, mem_Gamma3_iff,
    mem_Gamma1_iff, mem_Gamma2_iff] at ht1 ht2 ha hb hc hd hab hbc hcd
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Set.mem_union, mem_Gamma4_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-! ### 4. Word obstructions (`lem:word-obstructions`) -/

/-- Word obstructions for 3 gaps of total weight 9 (`lem:word-obstructions`(i)). -/
theorem word_obstructions_three_nine {g : List ℕ} (hlen : g.length = 3)
    (hres : GapRestrictions g) (hsum : g.sum = 9) :
    (ContainsP1 g true 0 ∨ ContainsP2 g true 4) ∧
    (ContainsP2 g false 3 ∨ ContainsP3 g false 0 ∨ ContainsP4 g false 1) := by
  obtain ⟨a, b, c, rfl⟩ := list_eq_three hlen
  obtain ⟨ha, hb, hc, hab, hbc⟩ := gapRestrictions_three_unpack hres
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero, mem_Gamma1_iff,
    mem_Gamma2_iff] at hsum ha hb hc hab hbc
  simp only [containsP1_def, containsP2_def, containsP3_def, containsP4_def]
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;> first | omega | decide
/-- Word obstructions for 3 gaps of total weight 15 (`lem:word-obstructions`(i)). -/
theorem word_obstructions_three_fifteen {g : List ℕ} (hlen : g.length = 3)
    (hres : GapRestrictions g) (hsum : g.sum = 15) :
    ContainsP5 g true 0 ∧ ContainsP5 g false 2 := by
  obtain ⟨a, b, c, rfl⟩ := list_eq_three hlen
  obtain ⟨ha, hb, hc, _, _⟩ := gapRestrictions_three_unpack hres
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero, mem_Gamma1_iff] at hsum ha hb hc
  rw [show [a, b, c] = [5, 5, 5] by simp only [List.cons.injEq, and_true]; omega,
    containsP5_def, containsP5_def]; decide
/-- Word obstructions for 4 gaps of total weight 9 (`lem:word-obstructions`(ii)). -/
theorem word_obstructions_four_nine {g : List ℕ} (hlen : g.length = 4)
    (hres : GapRestrictions g) (_ht1 : (g.take 3).sum ∈ Gamma3) (_ht2 : (g.drop 1).sum ∈ Gamma3)
    (hsum : g.sum = 9) :
    (ContainsP1 g true 0 ∨ ContainsP2 g true 4) ∧
    (ContainsP2 g false 3 ∨ ContainsP3 g false 0 ∨ ContainsP4 g false 1) := by
  obtain ⟨a, b, c, d, rfl⟩ := list_eq_four hlen
  obtain ⟨ha, hb, hc, hd, hab, hbc, hcd⟩ := gapRestrictions_four_unpack hres
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero, mem_Gamma1_iff,
    mem_Gamma2_iff] at hsum ha hb hc hd hab hbc hcd
  simp only [containsP1_def, containsP2_def, containsP3_def, containsP4_def]
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl <;>
    first | omega | decide
/-- Word obstructions for 4 gaps of total weight 12 (`lem:word-obstructions`(ii)). -/
theorem word_obstructions_four_twelve {g : List ℕ} (hlen : g.length = 4)
    (hres : GapRestrictions g) (ht1 : (g.take 3).sum ∈ Gamma3) (ht2 : (g.drop 1).sum ∈ Gamma3)
    (hsum : g.sum = 12) :
    (ContainsP1 g true 0 ∨ ContainsP2 g true 6 ∨ ContainsP2 g true 7 ∨ ContainsP3 g true 2) ∧
    (ContainsP3 g false 0 ∨ ContainsP4 g false 3 ∨
      ContainsP4 g false 4 ∨ ContainsP3 g false 5) := by
  obtain ⟨a, b, c, d, rfl⟩ := list_eq_four hlen
  obtain ⟨ha, hb, hc, hd, hab, hbc, hcd⟩ := gapRestrictions_four_unpack hres
  simp only [List.take, List.drop, List.sum_cons, List.sum_nil, Nat.add_zero, mem_Gamma3_iff,
    mem_Gamma1_iff, mem_Gamma2_iff] at ht1 ht2 hsum ha hb hc hd hab hbc hcd
  have ha' : a = 1 ∨ a = 2 ∨ a = 5 := by omega
  have hd' : d = 1 ∨ d = 2 ∨ d = 5 := by omega
  simp only [containsP1_def, containsP2_def, containsP3_def, containsP4_def]
  rcases ha' with rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl <;>
    first | omega | decide
/-- Word obstructions for 4 gaps of total weight 14 (`lem:word-obstructions`(ii)). -/
theorem word_obstructions_four_fourteen {g : List ℕ} (hlen : g.length = 4)
    (hres : GapRestrictions g) (ht1 : (g.take 3).sum ∈ Gamma3) (ht2 : (g.drop 1).sum ∈ Gamma3)
    (hsum : g.sum = 14) :
    (ContainsP1 g true 0 ∨ ContainsP2 g true 9) ∧
    (ContainsP2 g false 3 ∨ ContainsP3 g false 0 ∨ ContainsP4 g false 6) := by
  obtain ⟨a, b, c, d, rfl⟩ := list_eq_four hlen
  obtain ⟨ha, hb, hc, hd, hab, hbc, hcd⟩ := gapRestrictions_four_unpack hres
  simp only [List.take, List.drop, List.sum_cons, List.sum_nil, Nat.add_zero, mem_Gamma3_iff,
    mem_Gamma1_iff, mem_Gamma2_iff] at ht1 ht2 hsum ha hb hc hd hab hbc hcd
  have ha' : a = 1 ∨ a = 3 := by omega
  have hd' : d = 1 ∨ d = 3 := by omega
  simp only [containsP1_def, containsP2_def, containsP3_def, containsP4_def]
  rcases ha' with rfl | rfl <;> rcases hd' with rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl <;>
    first | omega | decide
/-- Word obstructions for 4 gaps of total weight 15 (`lem:word-obstructions`(ii)). -/
theorem word_obstructions_four_fifteen {g : List ℕ} (hlen : g.length = 4)
    (hres : GapRestrictions g) (ht1 : (g.take 3).sum ∈ Gamma3) (ht2 : (g.drop 1).sum ∈ Gamma3)
    (hsum : g.sum = 15) :
    (ContainsP5 g true 0 ∨ ContainsP6 g true 2) ∧ (ContainsP6 g false 0 ∨ ContainsP5 g false 2) ∧
    (ContainsP6 g true 2 → g = [5, 5, 3, 2]) ∧ (ContainsP6 g false 0 → g = [2, 3, 5, 5]) := by
  obtain ⟨a, b, c, d, rfl⟩ := list_eq_four hlen
  obtain ⟨ha, hb, hc, hd, hab, hbc, hcd⟩ := gapRestrictions_four_unpack hres
  simp only [List.take, List.drop, List.sum_cons, List.sum_nil, Nat.add_zero, mem_Gamma3_iff,
    mem_Gamma1_iff, mem_Gamma2_iff] at ht1 ht2 hsum ha hb hc hd hab hbc hcd
  have ha' : a = 2 ∨ a = 5 := by omega
  have hd' : d = 2 ∨ d = 5 := by omega
  simp only [containsP5_def, containsP6_def]
  rcases ha' with rfl | rfl <;> rcases hd' with rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl <;>
    first | omega | decide

/-! ### 5. Small gap spectra (`thm:small-spectra`) and disproof of symmetry -/

private abbrev smallD : Finset ℕ := {5, 7, 9, 10, 12, 13, 15, 18, 23, 26, 31, 36, 41}
private abbrev smallU : Finset ℕ := {3, 4, 6, 8, 11, 14, 16, 17, 19, 20, 21, 24, 27, 32, 37, 42}

private lemma mem_D_small {x : ℕ} (hx : x ∈ smallD) : x ∈ downSet := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (apply small_types.2.1; simp; done) | (apply small_types.2.2.1; simp)

private lemma mem_U_small {x : ℕ} (hx : x ∈ smallU) : x ∈ upSet := by
  have h3 : ∀ a b, 1 ≤ a ∧ a ≤ b ∧ b ≤ 5 → 5 * a + 3 * b ∈ upSet := fun a b h ↦
    small_types.2.2.2.1 ⟨a, b, h.1, h.2.1, h.2.2, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> first
    | (apply small_types.1; simp; done) | (apply small_types.2.2.2.2; simp; done)
    | exact h3 1 1 (by decide) | exact h3 1 2 (by decide) | exact h3 1 3 (by decide)
    | exact h3 2 2 (by decide) | exact h3 1 4 (by decide) | exact h3 2 3 (by decide)
    | exact h3 1 5 (by decide) | exact h3 3 3 (by decide) | exact h3 3 4 (by decide)
    | exact h3 4 4 (by decide)

private lemma not_down_and_up {x : ℕ} (hD : x ∈ downSet) (hU : x ∈ upSet) : False :=
  Set.disjoint_left.mp downSet_disjoint_upSet hD hU
private lemma contra_D {x : ℕ} (hD : x ∈ downSet) (y : ℕ) (heq : x = y) (hy : y ∈ smallU) :
    False := not_down_and_up (heq ▸ hD) (mem_U_small hy)
private lemma contra_U {x : ℕ} (hU : x ∈ upSet) (y : ℕ) (heq : x = y) (hy : y ∈ smallD) :
    False := not_down_and_up (mem_D_small hy) (heq ▸ hU)

private lemma absurd_card {E : Set ℕ} {ℓ n m : ℕ} (hcard : (E ∩ Set.Icc n (n + m)).ncard = ℓ + 1)
    (n0 : ℕ) (hn : n = n0) (S : Finset ℕ) (hS : ℓ + 2 ≤ S.card)
    (hsub : ∀ x ∈ S, x ∈ E ∧ n0 ≤ x ∧ x ≤ n0 + m) : False := by
  subst hn; have hfin := (Set.finite_Icc n (n + m)).subset (Set.inter_subset_right (s := E))
  have hle : (S : Set ℕ).ncard ≤ (E ∩ Set.Icc n (n + m)).ncard :=
    Set.ncard_le_ncard (fun x hx ↦ ⟨(hsub x hx).1, (hsub x hx).2.1, (hsub x hx).2.2⟩) hfin
  rw [Set.ncard_coe_finset, hcard] at hle; omega
private lemma absurd_D_card {ℓ n m : ℕ} (hcard : (downSet ∩ Set.Icc n (n + m)).ncard = ℓ + 1)
    (n0 : ℕ) (hn : n = n0) (S : Finset ℕ) (hS : ℓ + 2 ≤ S.card)
    (hsub : ∀ x ∈ S, x ∈ smallD ∧ n0 ≤ x ∧ x ≤ n0 + m) : False :=
  absurd_card hcard n0 hn S hS fun x hx ↦ ⟨mem_D_small (hsub x hx).1, (hsub x hx).2⟩
private lemma absurd_U_card {ℓ n m : ℕ} (hcard : (upSet ∩ Set.Icc n (n + m)).ncard = ℓ + 1)
    (n0 : ℕ) (hn : n = n0) (S : Finset ℕ) (hS : ℓ + 2 ≤ S.card)
    (hsub : ∀ x ∈ S, x ∈ smallU ∧ n0 ≤ x ∧ x ≤ n0 + m) : False :=
  absurd_card hcard n0 hn S hS fun x hx ↦ ⟨mem_U_small (hsub x hx).1, (hsub x hx).2⟩

private lemma occP1_down {k ℓ q : ℕ} (h : ContainsP1 (consecutiveGapVector downSet k ℓ) true q) :
    Nat.nth (· ∈ downSet) k + q = 9 ∨ Nat.nth (· ∈ downSet) k + q = 12 := by
  simpa only [↓reduceIte, occP1_eq, Set.mem_insert_iff, Set.mem_singleton_iff] using
    mem_occP1_of_containsP1 true h
private lemma occP2_elim {isDown : Bool} {k ℓ q : ℕ}
    (h : ContainsP2 (consecutiveGapVector (if isDown then downSet else upSet) k ℓ) isDown q) :
    False := by have hm := mem_occP2_of_containsP2 isDown h; rwa [occP2_eq] at hm
private lemma occP3_down {k ℓ q : ℕ} (h : ContainsP3 (consecutiveGapVector downSet k ℓ) true q) :
    Nat.nth (· ∈ downSet) k + q = 4 := by
  simpa only [↓reduceIte, occP3_eq, Set.mem_singleton_iff] using mem_occP3_of_containsP3 true h
private lemma occP3_up {k ℓ q : ℕ} (h : ContainsP3 (consecutiveGapVector upSet k ℓ) false q) :
    Nat.nth (· ∈ upSet) k + q = 4 := by
  simpa only [Bool.false_eq_true, ↓reduceIte, occP3_eq, Set.mem_singleton_iff] using
    mem_occP3_of_containsP3 false h
private lemma occP4_up {k ℓ q : ℕ} (h : ContainsP4 (consecutiveGapVector upSet k ℓ) false q) :
    Nat.nth (· ∈ upSet) k + q = 9 ∨ Nat.nth (· ∈ upSet) k + q = 12 := by
  simpa only [Bool.false_eq_true, ↓reduceIte, occP4_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff] using mem_occP4_of_containsP4 false h
private lemma occP5_elim {isDown : Bool} {k ℓ q : ℕ}
    (h : ContainsP5 (consecutiveGapVector (if isDown then downSet else upSet) k ℓ) isDown q) :
    False := by have hm := mem_occP5_of_containsP5 isDown h; rwa [occP5_eq] at hm
private lemma occP6_down {k ℓ q : ℕ} (h : ContainsP6 (consecutiveGapVector downSet k ℓ) true q) :
    Nat.nth (· ∈ downSet) k + q = 20 ∨ Nat.nth (· ∈ downSet) k + q = 25 ∨
      Nat.nth (· ∈ downSet) k + q = 30 ∨ Nat.nth (· ∈ downSet) k + q = 35 := by
  simpa only [↓reduceIte, occP6_eq, Set.mem_insert_iff, Set.mem_singleton_iff] using
    mem_occP6_of_containsP6 true h
private lemma occP6_up {k ℓ q : ℕ} (h : ContainsP6 (consecutiveGapVector upSet k ℓ) false q) :
    Nat.nth (· ∈ upSet) k + q = 20 ∨ Nat.nth (· ∈ upSet) k + q = 25 ∨
      Nat.nth (· ∈ upSet) k + q = 30 ∨ Nat.nth (· ∈ upSet) k + q = 35 := by
  simpa only [Bool.false_eq_true, ↓reduceIte, occP6_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff] using mem_occP6_of_containsP6 false h

private lemma ncard_of_consecutiveGapVector {E : Set ℕ} (hE : E.Infinite) {k ℓ m : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hsum : (consecutiveGapVector E k ℓ).sum = m) :
    Nat.nth (· ∈ E) k ∈ E ∧ Nat.nth (· ∈ E) k + m ∈ E ∧
      (E ∩ Set.Icc (Nat.nth (· ∈ E) k) (Nat.nth (· ∈ E) k + m)).ncard = ℓ + 1 := by
  rw [consecutiveGapVector_sum hE] at hsum; refine (mem_gapOccurrences_iff hE hℓ hm).mp ?_
  rw [gapOccurrences_def]; exact ⟨hℓ, hm, k, fun hf ↦ absurd hf hE, rfl, hsum⟩
private lemma ncard_D {k ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (h : (consecutiveGapVector downSet k ℓ).sum = m) :
    Nat.nth (· ∈ downSet) k ∈ downSet ∧ Nat.nth (· ∈ downSet) k + m ∈ downSet ∧
      (downSet ∩ Set.Icc (Nat.nth (· ∈ downSet) k) (Nat.nth (· ∈ downSet) k + m)).ncard = ℓ + 1 :=
  ncard_of_consecutiveGapVector downSet_infinite hℓ hm h

private lemma ncard_U {k ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (h : (consecutiveGapVector upSet k ℓ).sum = m) :
    Nat.nth (· ∈ upSet) k ∈ upSet ∧ Nat.nth (· ∈ upSet) k + m ∈ upSet ∧
      (upSet ∩ Set.Icc (Nat.nth (· ∈ upSet) k) (Nat.nth (· ∈ upSet) k + m)).ncard = ℓ + 1 :=
  ncard_of_consecutiveGapVector upSet_infinite hℓ hm h

/-- Third down gap spectrum `D₃ = Γ₃ = {3, 4, 5, 6, 7, 8, 10, 11, 13}`. -/
theorem downSpectrum_three_eq : downSpectrum 3 = Gamma3 := by
  refine Set.Subset.antisymm ?_ (gamma3_subset_inter.trans Set.inter_subset_left)
  intro m hm; rw [downSpectrum_def, gapSpectrum_def] at hm; obtain ⟨_, k, _, hdiff⟩ := hm
  have hsum : (consecutiveGapVector downSet k 3).sum = m := by
    rw [consecutiveGapVector_sum downSet_infinite, hdiff]
  have hres := gapRestrictions_consecutiveGapVector_downSet k 3
  have harith := arithmetic_reduction_three (consecutiveGapVector_length downSet k 3) hres
  rw [hsum] at harith; rcases harith with hm3 | (rfl | rfl)
  · exact hm3
  · exfalso; have ⟨_, hn9D, hcard⟩ := ncard_D (by decide) (by decide) hsum
    rcases (word_obstructions_three_nine
      (consecutiveGapVector_length downSet k 3) hres hsum).1 with hP1 | hP2
    · rcases occP1_down hP1 with h9 | h12
      · exact absurd_D_card hcard 9 (by omega) {9, 10, 12, 13, 15} (by decide) (by decide)
      · exact contra_D hn9D 21 (by omega) (by decide)
    · exact occP2_elim (isDown := true) hP2
  · exfalso; exact occP5_elim (isDown := true) (word_obstructions_three_fifteen
      (consecutiveGapVector_length downSet k 3) hres hsum).1

/-- Third up gap spectrum `U₃ = Γ₃ = {3, 4, 5, 6, 7, 8, 10, 11, 13}`. -/
theorem upSpectrum_three_eq : upSpectrum 3 = Gamma3 := by
  refine Set.Subset.antisymm ?_ (gamma3_subset_inter.trans Set.inter_subset_right)
  intro m hm; rw [upSpectrum_def, gapSpectrum_def] at hm; obtain ⟨_, k, _, hdiff⟩ := hm
  have hsum : (consecutiveGapVector upSet k 3).sum = m := by
    rw [consecutiveGapVector_sum upSet_infinite, hdiff]
  have hres := gapRestrictions_consecutiveGapVector_upSet k 3
  have harith := arithmetic_reduction_three (consecutiveGapVector_length upSet k 3) hres
  rw [hsum] at harith; rcases harith with hm3 | (rfl | rfl)
  · exact hm3
  · exfalso; have ⟨_, hn9U, hcard⟩ := ncard_U (by decide) (by decide) hsum
    rcases (word_obstructions_three_nine
      (consecutiveGapVector_length upSet k 3) hres hsum).2 with hP2 | hP3 | hP4
    · exact occP2_elim (isDown := false) hP2
    · have h4 := occP3_up hP3; exact contra_U hn9U 13 (by omega) (by decide)
    · rcases occP4_up hP4 with h8 | h11
      · exact absurd_U_card hcard 8 (by omega) {8, 11, 14, 16, 17} (by decide) (by decide)
      · exact absurd_U_card hcard 11 (by omega) {11, 14, 16, 17, 19} (by decide) (by decide)
  · exfalso; exact occP5_elim (isDown := false) (word_obstructions_three_fifteen
      (consecutiveGapVector_length upSet k 3) hres hsum).2

private lemma four_not_mem_spectrum_four {E F : Set ℕ} (hE : E.Infinite) (hF : F.Infinite)
    (hdisj : Disjoint E F) (hF1 : gapSpectrum F 1 = Gamma1)
    (hresE : ∀ k, GapRestrictions (consecutiveGapVector E k 4))
    (ha : ∃ a ∈ F, ∀ k, (∀ j ≤ 4, Nat.nth (· ∈ E) k + j ∈ E) → a < Nat.nth (· ∈ E) k) :
    4 ∉ gapSpectrum E 4 := by
  classical
  intro hm; rw [gapSpectrum_def] at hm; obtain ⟨_, k, _, hdiff⟩ := hm
  have hsum : (consecutiveGapVector E k 4).sum = 4 := by rw [consecutiveGapVector_sum hE, hdiff]
  have hall1 : consecutiveGapVector E k 4 = [1, 1, 1, 1] := by
    have hlen := consecutiveGapVector_length E k 4; have hres := hresE k
    match hgeq : consecutiveGapVector E k 4 with
    | [a, b, c, d] =>
      rw [hgeq] at hres hsum; obtain ⟨ha, hb, hc, hd, _, _, _⟩ := gapRestrictions_four_unpack hres
      simp only [mem_Gamma1_iff, List.sum_cons, List.sum_nil, Nat.add_zero] at ha hb hc hd hsum
      simp only [List.cons.injEq, and_true]; omega
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [hgeq] at hlen
  have h1 : ∀ j ≤ 4, Nat.nth (· ∈ E) k + j ∈ E := fun j hj ↦
    (isPartialSum_consecutiveGapVector_iff hE k 4 j (by omega)).mp
      (by rw [hall1]; interval_cases j <;> decide)
  obtain ⟨a, haF, han⟩ := ha; have han' := han k h1; set n := Nat.nth (· ∈ E) k
  have hex : ∃ j, n ≤ Nat.nth (· ∈ F) j := ⟨n, (Nat.nth_strictMono hF).id_le n⟩
  let j := Nat.find hex; have hj_ge : n ≤ Nat.nth (· ∈ F) j := Nat.find_spec hex
  have hj_pos : 0 < j := by
    by_contra hj0
    have hj_eq : j = 0 := by omega
    rw [hj_eq] at hj_ge
    have hrange : Set.range (Nat.nth (· ∈ F)) = F := Nat.range_nth_of_infinite hF
    obtain ⟨m, hm⟩ : a ∈ Set.range (Nat.nth (· ∈ F)) := by rwa [hrange]
    have h0le := nth_mono_le hF (Nat.zero_le m); omega
  have hprev : Nat.nth (· ∈ F) (j - 1) < n := Nat.lt_of_not_ge (Nat.find_min hex (by omega))
  have hnext : n + 5 ≤ Nat.nth (· ∈ F) j := by
    by_contra hlt
    have hmemE : Nat.nth (· ∈ F) j ∈ E := by
      have := h1 (Nat.nth (· ∈ F) j - n) (by omega)
      rwa [show n + (Nat.nth (· ∈ F) j - n) = Nat.nth (· ∈ F) j by omega] at this
    exact Set.disjoint_left.mp hdisj hmemE (Nat.nth_mem_of_infinite hF j)
  have hgap : Nat.nth (· ∈ F) (j - 1 + 1) - Nat.nth (· ∈ F) (j - 1) ∈ Gamma1 := by
    rw [← hF1, gapSpectrum_def]; exact ⟨le_rfl, j - 1, fun hf ↦ absurd hf hF, rfl⟩
  rw [show j - 1 + 1 = j by omega, mem_Gamma1_iff] at hgap; omega

private lemma four_setup {E : Set ℕ} (hE : E.Infinite) (h3 : gapSpectrum E 3 = Gamma3)
    (hresE : ∀ k, GapRestrictions (consecutiveGapVector E k 4)) {k m : ℕ}
    (hdiff : Nat.nth (· ∈ E) (k + 4) - Nat.nth (· ∈ E) k = m) :
    (consecutiveGapVector E k 4).sum = m ∧ GapRestrictions (consecutiveGapVector E k 4) ∧
      ((consecutiveGapVector E k 4).take 3).sum ∈ Gamma3 ∧
      ((consecutiveGapVector E k 4).drop 1).sum ∈ Gamma3 := by
  refine ⟨by rw [consecutiveGapVector_sum hE, hdiff], hresE k, ?_, ?_⟩
  · rw [consecutiveGapVector_take E k 4 3 (by decide), ← h3]
    exact consecutiveGapVector_mem_gapSpectrum hE k 3 (by decide)
  · rw [consecutiveGapVector_drop, ← h3]
    exact consecutiveGapVector_mem_gapSpectrum hE (k + 1) 3 (by decide)

private lemma four_setup_D {k m : ℕ}
    (h : Nat.nth (· ∈ downSet) (k + 4) - Nat.nth (· ∈ downSet) k = m) :
    (consecutiveGapVector downSet k 4).sum = m ∧
      GapRestrictions (consecutiveGapVector downSet k 4) ∧
      ((consecutiveGapVector downSet k 4).take 3).sum ∈ Gamma3 ∧
      ((consecutiveGapVector downSet k 4).drop 1).sum ∈ Gamma3 :=
  four_setup downSet_infinite (downSpectrum_def 3 ▸ downSpectrum_three_eq)
    (fun k ↦ gapRestrictions_consecutiveGapVector_downSet k 4) h

private lemma four_setup_U {k m : ℕ}
    (h : Nat.nth (· ∈ upSet) (k + 4) - Nat.nth (· ∈ upSet) k = m) :
    (consecutiveGapVector upSet k 4).sum = m ∧
      GapRestrictions (consecutiveGapVector upSet k 4) ∧
      ((consecutiveGapVector upSet k 4).take 3).sum ∈ Gamma3 ∧
      ((consecutiveGapVector upSet k 4).drop 1).sum ∈ Gamma3 :=
  four_setup upSet_infinite (upSpectrum_def 3 ▸ upSpectrum_three_eq)
    (fun k ↦ gapRestrictions_consecutiveGapVector_upSet k 4) h

/-- Refined 4-gap occurrence set `D₄(9) = ∅`. -/
theorem downOccurrences_four_nine : downOccurrences 4 9 = ∅ := by
  ext n; simp only [Set.mem_empty_iff_false, iff_false]; intro hn
  rw [downOccurrences_def, gapOccurrences_def] at hn; obtain ⟨_, _, k, _, rfl, hdiff⟩ := hn
  have ⟨hsum, hres, ht1, ht2⟩ := four_setup_D hdiff
  have ⟨_, hn9D, hcard⟩ := ncard_D (by decide) (by decide) hsum
  rcases (word_obstructions_four_nine (consecutiveGapVector_length downSet k 4)
    hres ht1 ht2 hsum).1 with hP1 | hP2
  · rcases occP1_down hP1 with h9 | h12
    · exact absurd_D_card hcard 9 (by omega) {9, 10, 12, 13, 15, 18} (by decide) (by decide)
    · exact contra_D hn9D 21 (by omega) (by decide)
  · exact occP2_elim (isDown := true) hP2

/-- Refined 4-gap occurrence set `U₄(9) = {8}`. -/
theorem upOccurrences_four_nine : upOccurrences 4 9 = {8} := by
  ext n; simp only [Set.mem_singleton_iff]; constructor
  · intro hn; rw [upOccurrences_def, gapOccurrences_def] at hn
    obtain ⟨_, _, k, _, rfl, hdiff⟩ := hn; have ⟨hsum, hres, ht1, ht2⟩ := four_setup_U hdiff
    have ⟨_, hn9U, hcard⟩ := ncard_U (by decide) (by decide) hsum
    rcases (word_obstructions_four_nine (consecutiveGapVector_length upSet k 4)
      hres ht1 ht2 hsum).2 with hP2 | hP3 | hP4
    · exact absurd (occP2_elim (isDown := false) hP2) False.elim
    · have h4 := occP3_up hP3; exact absurd (contra_U hn9U 13 (by omega) (by decide)) False.elim
    · rcases occP4_up hP4 with h8 | h11
      · omega
      · exact absurd (absurd_U_card hcard 11 (by omega) {11, 14, 16, 17, 19, 20}
          (by decide) (by decide)) False.elim
  · rintro rfl; rw [mem_upOccurrences_iff (by decide) (by decide)]
    refine ⟨mem_U_small (by decide), mem_U_small (by decide), ?_⟩
    have hset : upSet ∩ Set.Icc 8 (8 + 9) = (({8, 11, 14, 16, 17} : Finset ℕ) : Set ℕ) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨hxU, _, _⟩ ↦ by interval_cases x <;>
        first | decide | exact absurd (contra_U hxU _ rfl (by decide)) False.elim,
        by rintro (rfl | rfl | rfl | rfl | rfl) <;>
          exact ⟨mem_U_small (by decide), by decide, by decide⟩⟩
    rw [hset, Set.ncard_coe_finset]; decide

private lemma excluded_four_downSet {m : ℕ} (hm : m = 12 ∨ m = 14 ∨ m = 15) :
    m ∉ downSpectrum 4 := by
  intro hmem; rw [downSpectrum_def, gapSpectrum_def] at hmem; obtain ⟨_, k, _, hdiff⟩ := hmem
  have ⟨hsum, hres, ht1, ht2⟩ := four_setup_D hdiff
  rcases hm with rfl | rfl | rfl
  · have ⟨_, hn12D, _⟩ := ncard_D (by decide) (by decide) hsum
    rcases (word_obstructions_four_twelve (consecutiveGapVector_length downSet k 4)
      hres ht1 ht2 hsum).1 with hP1 | hP2 | hP2 | hP3
    · rcases occP1_down hP1 with h9 | h12
      · exact contra_D hn12D 21 (by omega) (by decide)
      · exact contra_D hn12D 24 (by omega) (by decide)
    · exact occP2_elim (isDown := true) hP2
    · exact occP2_elim (isDown := true) hP2
    · have h4 := occP3_down hP3; exact contra_D hn12D 14 (by omega) (by decide)
  · have ⟨_, _, hcard⟩ := ncard_D (by decide) (by decide) hsum
    rcases (word_obstructions_four_fourteen (consecutiveGapVector_length downSet k 4)
      hres ht1 ht2 hsum).1 with hP1 | hP2
    · rcases occP1_down hP1 with h9 | h12
      · exact absurd_D_card hcard 9 (by omega) {9, 10, 12, 13, 15, 18} (by decide) (by decide)
      · exact absurd_D_card hcard 12 (by omega) {12, 13, 15, 18, 23, 26} (by decide) (by decide)
    · exact occP2_elim (isDown := true) hP2
  · have hw := word_obstructions_four_fifteen
      (consecutiveGapVector_length downSet k 4) hres ht1 ht2 hsum
    rcases hw.1 with hP5 | hP6
    · exact occP5_elim (isDown := true) hP5
    · have h8D : Nat.nth (· ∈ downSet) k + 8 ∈ downSet := by
        apply mem_D_small; simp only [Finset.mem_insert, Finset.mem_singleton]
        have := occP6_down hP6; omega
      have hps := (isPartialSum_consecutiveGapVector_iff downSet_infinite k 4 8 (by omega)).mpr h8D
      rw [hw.2.2.1 hP6] at hps; exact absurd hps (by decide)

private lemma excluded_four_upSet {m : ℕ} (hm : m = 12 ∨ m = 14 ∨ m = 15) :
    m ∉ upSpectrum 4 := by
  intro hmem; rw [upSpectrum_def, gapSpectrum_def] at hmem; obtain ⟨_, k, _, hdiff⟩ := hmem
  have ⟨hsum, hres, ht1, ht2⟩ := four_setup_U hdiff
  rcases hm with rfl | rfl | rfl
  · have ⟨hnU, hn12U, hcard⟩ := ncard_U (by decide) (by decide) hsum
    rcases (word_obstructions_four_twelve (consecutiveGapVector_length upSet k 4)
      hres ht1 ht2 hsum).2 with hP3 | hP4 | hP4 | hP3
    · have h4 := occP3_up hP3
      exact absurd_U_card hcard 4 (by omega) {4, 6, 8, 11, 14, 16} (by decide) (by decide)
    · rcases occP4_up hP4 with h6 | h9
      · exact contra_U hn12U 18 (by omega) (by decide)
      · exact contra_U hnU 9 (by omega) (by decide)
    · rcases occP4_up hP4 with h5 | h8
      · exact contra_U hnU 5 (by omega) (by decide)
      · exact absurd_U_card hcard 8 (by omega) {8, 11, 14, 16, 17, 19} (by decide) (by decide)
    · have h4 := occP3_up hP3; omega
  · have ⟨_, hn14U, hcard⟩ := ncard_U (by decide) (by decide) hsum
    rcases (word_obstructions_four_fourteen (consecutiveGapVector_length upSet k 4)
      hres ht1 ht2 hsum).2 with hP2 | hP3 | hP4
    · exact occP2_elim (isDown := false) hP2
    · have h4 := occP3_up hP3; exact contra_U hn14U 18 (by omega) (by decide)
    · rcases occP4_up hP4 with h3 | h6
      · exact absurd_U_card hcard 3 (by omega) {3, 4, 6, 8, 11, 14} (by decide) (by decide)
      · exact absurd_U_card hcard 6 (by omega) {6, 8, 11, 14, 16, 17} (by decide) (by decide)
  · have hw := word_obstructions_four_fifteen
      (consecutiveGapVector_length upSet k 4) hres ht1 ht2 hsum
    rcases hw.2.1 with hP6 | hP5
    · have h7U : Nat.nth (· ∈ upSet) k + 7 ∈ upSet := by
        apply mem_U_small; simp only [Finset.mem_insert, Finset.mem_singleton]
        have := occP6_up hP6; omega
      have hps := (isPartialSum_consecutiveGapVector_iff upSet_infinite k 4 7 (by omega)).mpr h7U
      rw [hw.2.2.2 hP6] at hps; exact absurd hps (by decide)
    · exact occP5_elim (isDown := false) hP5

/-- Fourth down gap spectrum `D₄ = Γ₄ = {5, 6, 7, 8, 10, 11, 13, 16, 18}`. -/
theorem downSpectrum_four_eq : downSpectrum 4 = Gamma4 := by
  refine Set.Subset.antisymm ?_ (gamma4_subset_inter.trans Set.inter_subset_left)
  intro m hm; have hm' := hm; rw [downSpectrum_def, gapSpectrum_def] at hm'
  obtain ⟨_, k, _, hdiff⟩ := hm'; have ⟨hsum, hres, ht1, ht2⟩ := four_setup_D hdiff
  have harith := arithmetic_reduction_four (consecutiveGapVector_length downSet k 4) hres ht1 ht2
  rw [hsum] at harith; rcases harith with hm4 | (rfl | rfl | rfl | rfl | rfl)
  · exact hm4
  · refine absurd (downSpectrum_def 4 ▸ hm) (four_not_mem_spectrum_four downSet_infinite
      upSet_infinite downSet_disjoint_upSet (upSpectrum_def 1 ▸ upSpectrum_one_eq)
      (fun k ↦ gapRestrictions_consecutiveGapVector_downSet k 4)
      ⟨3, mem_U_small (by decide), fun k h1 ↦ ?_⟩)
    have h2 : 2 ≤ Nat.nth (· ∈ downSet) k :=
      (mem_downSet_iff.mp (Nat.nth_mem_of_infinite downSet_infinite k)).1
    by_contra hle; exact contra_D (h1 (3 - Nat.nth (· ∈ downSet) k) (by omega)) 3 (by omega)
      (by decide)
  · exfalso; have hne := (mem_downSpectrum_iff_nonempty (by decide) (by decide)).mp hm
    rw [downOccurrences_four_nine] at hne; exact hne.ne_empty rfl
  · exact absurd hm (excluded_four_downSet (by simp))
  · exact absurd hm (excluded_four_downSet (by simp))
  · exact absurd hm (excluded_four_downSet (by simp))

/-- Fourth up gap spectrum `U₄ = Γ₄ ∪ {9}`. -/
theorem upSpectrum_four_eq : upSpectrum 4 = Gamma4 ∪ {9} := by
  refine Set.Subset.antisymm ?_ ?_
  · intro m hm; have hm' := hm; rw [upSpectrum_def, gapSpectrum_def] at hm'
    obtain ⟨_, k, _, hdiff⟩ := hm'; have ⟨hsum, hres, ht1, ht2⟩ := four_setup_U hdiff
    have harith := arithmetic_reduction_four (consecutiveGapVector_length upSet k 4) hres ht1 ht2
    rw [hsum] at harith; rcases harith with hm4 | (rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl hm4
    · refine absurd (upSpectrum_def 4 ▸ hm) (four_not_mem_spectrum_four upSet_infinite
        downSet_infinite downSet_disjoint_upSet.symm (downSpectrum_def 1 ▸ downSpectrum_one_eq)
        (fun k ↦ gapRestrictions_consecutiveGapVector_upSet k 4) ⟨2, two_mem_downSet, fun k _ ↦ ?_⟩)
      have h2 : 2 ≤ Nat.nth (· ∈ upSet) k :=
        (mem_upSet_iff.mp (Nat.nth_mem_of_infinite upSet_infinite k)).1
      by_contra hle; exact not_down_and_up two_mem_downSet
        ((show Nat.nth (· ∈ upSet) k = 2 by omega) ▸ Nat.nth_mem_of_infinite upSet_infinite k)
    · exact Or.inr rfl
    · exact absurd hm (excluded_four_upSet (by simp))
    · exact absurd hm (excluded_four_upSet (by simp))
    · exact absurd hm (excluded_four_upSet (by simp))
  · refine Set.union_subset (gamma4_subset_inter.trans Set.inter_subset_right) ?_
    rw [Set.singleton_subset_iff, mem_upSpectrum_iff_nonempty (by decide) (by decide),
      upOccurrences_four_nine]; exact Set.singleton_nonempty 8

/-- Main theorem on the 3rd and 4th gap spectra (`thm:small-spectra`). -/
theorem thm_small_spectra :
    downSpectrum 3 = Gamma3 ∧ upSpectrum 3 = Gamma3 ∧ downSpectrum 4 = Gamma4 ∧
      downSpectrum 4 = upSpectrum 4 \ {9} ∧ downOccurrences 4 9 = ∅ ∧
      upOccurrences 4 9 = {8} := by
  refine ⟨downSpectrum_three_eq, upSpectrum_three_eq, downSpectrum_four_eq, ?_,
    downOccurrences_four_nine, upOccurrences_four_nine⟩
  rw [downSpectrum_four_eq, upSpectrum_four_eq]
  ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, mem_Gamma4_iff]; omega

/-- Disproof of the Chung–Graham–Spiro spectrum symmetry conjecture (`conj:spectrum-symmetry`):
`D_ℓ = U_ℓ` fails at `ℓ = 4` because `9 ∈ U₄ \ D₄`. -/
theorem not_spectrum_symmetry_conjecture :
    ¬ ∀ ℓ : ℕ, 1 ≤ ℓ → downSpectrum ℓ = upSpectrum ℓ := by
  intro h; have h4 := h 4 (by decide); rw [downSpectrum_four_eq, upSpectrum_four_eq] at h4
  have h9 : (9 : ℕ) ∈ Gamma4 := h4.symm ▸ Or.inr rfl; rw [mem_Gamma4_iff] at h9; omega

end Papers.arxiv_2608_19886
