module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gyula Károlyi, József Solymosi, "A
   Salem-Spencer-Type Construction for Large Subsets of Integer Grids with No Isosceles Right
   Triangles", arXiv:2607.22828, https://arxiv.org/abs/2607.22828v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2607_22828.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.LinearCombination

/-!
# General Salem--Spencer Peeling Construction (`arXiv:2607.22828v1`)

This module formalizes the general Salem--Spencer-type peeling construction over the Gaussian
integers from Gyula Károlyi and József Solymosi's preprint *A Salem--Spencer-Type Construction for
Large Subsets of Integer Grids with No Isosceles Right Triangles* (`arXiv:2607.22828v1`), proved
under standard Lean axioms:

1. **Base-`β` digit expansion and injectivity**: `baseExpansion`, `alphabetWords`,
   `injOn_baseExpansion_alphabetWords`, and `IsIRTCarryFree.injOn_baseExpansion`.
2. **Digit positions, compositions, and Stirling bound**: `digitPositions`, `wordComposition`,
   `alphabetWordFinset`, `compositionFiber`, `card_piAntidiag_fin`,
   `exists_compositionFiber_card_ge_div_choose`, `card_compositionFiber_eq_multinomial`, and
   `exists_balanced_compositionFiber_card_ge`.
3. **Digitwise reduction and strong peeling induction**: `digitwise_irt_eq`,
   `peeling_digitPositions_eq`, and `isGaussianIRTFree_image_compositionFiber`.
4. **Radius bound and asymptotic lower bound**: `norm_baseExpansion_le`,
   `general_construction_set`, and `general_construction_asymptotic`.

## Main declarations

* `baseExpansion`, `alphabetWords`, `injOn_baseExpansion_alphabetWords`,
  `IsIRTCarryFree.injOn_baseExpansion`.
* `digitPositions`, `wordComposition`, `alphabetWordFinset`, `compositionFiber`,
  `card_piAntidiag_fin`, `exists_compositionFiber_card_ge_div_choose`,
  `card_compositionFiber_eq_multinomial`, `exists_balanced_compositionFiber_card_ge`.
* `digitwise_irt_eq`, `peeling_digitPositions_eq`, `isGaussianIRTFree_image_compositionFiber`.
* `norm_baseExpansion_le`, `general_construction_set`, `general_construction_asymptotic`.

## Source correspondence

* `main.tex` (`arXiv:2607.22828v1`):
  * Theorem 2.6 and Equation `\eqref{eq:general-asymptotic}`
    (lines 338--432): `general_construction_set`, `general_construction_asymptotic`.
  * Proof of Theorem 2.6 and Equation `\eqref{eq:digitwise}` (lines 358--431):
    `baseExpansion`, `injOn_baseExpansion_alphabetWords`, `digitPositions`, `wordComposition`,
    `card_piAntidiag_fin`, `exists_compositionFiber_card_ge_div_choose`,
    `card_compositionFiber_eq_multinomial`, `exists_balanced_compositionFiber_card_ge`,
    `digitwise_irt_eq`, `peeling_digitPositions_eq`, `isGaussianIRTFree_image_compositionFiber`,
    `norm_baseExpansion_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_22828

open Complex Finset
open scoped Nat

/-! ### Base-`β` digit expansion and injectivity -/

section BaseExpansion

/-- Base-`β` digit expansion `∑ j : Fin m, w j * β ^ (j : ℕ)` of an `m`-digit Gaussian word `w`. -/
def baseExpansion (β : GaussianInt) {m : ℕ} (w : Fin m → GaussianInt) : GaussianInt :=
  ∑ j : Fin m, w j * β ^ (j : ℕ)

/-- Definitional unfolding of `baseExpansion`. -/
theorem baseExpansion_def (β : GaussianInt) {m : ℕ} (w : Fin m → GaussianInt) :
    baseExpansion β w = ∑ j : Fin m, w j * β ^ (j : ℕ) := by rfl

@[simp, grind =]
theorem baseExpansion_zero (β : GaussianInt) (w : Fin 0 → GaussianInt) :
    baseExpansion β w = 0 := by simp [baseExpansion_def]

/-- Least-significant-digit decomposition of `baseExpansion` on words of length `m + 1`. -/
theorem baseExpansion_succ (β : GaussianInt) {m : ℕ} (w : Fin (m + 1) → GaussianInt) :
    baseExpansion β w = w 0 + β * baseExpansion β (fun j : Fin m ↦ w j.succ) := by
  rw [baseExpansion_def, baseExpansion_def, Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
  exact congrArg (w 0 + ·) (Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring)

/-- The set `P^m` of `m`-digit words whose coordinates all belong to `P ⊆ GaussianInt`. -/
def alphabetWords (P : Set GaussianInt) (m : ℕ) : Set (Fin m → GaussianInt) :=
  {w : Fin m → GaussianInt | ∀ j, w j ∈ P}

/-- Definitional unfolding of `alphabetWords`. -/
theorem alphabetWords_def (P : Set GaussianInt) (m : ℕ) :
    alphabetWords P m = {w : Fin m → GaussianInt | ∀ j, w j ∈ P} := by rfl

@[simp, grind =]
theorem mem_alphabetWords {P : Set GaussianInt} {m : ℕ} {w : Fin m → GaussianInt} :
    w ∈ alphabetWords P m ↔ ∀ j, w j ∈ P := by rfl

/-- If `β ≠ 0` and `P` is a partial residue system modulo `β`, then `baseExpansion β` is injective
on `m`-digit words over `P`. -/
theorem injOn_baseExpansion_alphabetWords {β : GaussianInt} {P : Set GaussianInt}
    (hβ : β ≠ 0) (hP : IsPartialResidueSystem β P) (m : ℕ) :
    Set.InjOn (baseExpansion β (m := m)) (alphabetWords P m) := by
  induction m with
  | zero => intro u _ v _ _; funext j; exact Fin.elim0 j
  | succ m ih =>
    intro u hu v hv huv
    rw [baseExpansion_succ, baseExpansion_succ] at huv
    have hdvd : β ∣ u 0 - v 0 :=
      ⟨baseExpansion β (fun j ↦ v j.succ) - baseExpansion β (fun j ↦ u j.succ),
        by linear_combination huv⟩
    have h0 : u 0 = v 0 := by
      by_contra hne
      exact isPartialResidueSystem_iff.mp hP (u 0) (mem_alphabetWords.mp hu 0)
        (v 0) (mem_alphabetWords.mp hv 0) hne hdvd
    have hmul : β * baseExpansion β (fun j ↦ u j.succ) =
        β * baseExpansion β (fun j ↦ v j.succ) := by linear_combination huv - h0
    have htail := ih (mem_alphabetWords.mpr fun j ↦ mem_alphabetWords.mp hu j.succ)
      (mem_alphabetWords.mpr fun j ↦ mem_alphabetWords.mp hv j.succ) (mul_left_cancel₀ hβ hmul)
    exact funext fun j ↦ Fin.cases h0 (fun k ↦ congrFun htail k) j

/-- For any IRT-carry-free alphabet `P` in base `β`, `baseExpansion β` is injective on `P^m`. -/
theorem IsIRTCarryFree.injOn_baseExpansion {β : GaussianInt} {P : Set GaussianInt}
    (hcf : IsIRTCarryFree β P) (m : ℕ) :
    Set.InjOn (baseExpansion β (m := m)) (alphabetWords P m) := by
  obtain ⟨hnt, hprs, -⟩ := isIRTCarryFree_iff.mp hcf
  exact injOn_baseExpansion_alphabetWords (isNontrivialGaussian_iff.mp hnt).1 hprs m

end BaseExpansion

/-! ### Digit positions, word compositions, and multinomial fibers -/

section CompositionsAndStirling

/-- The set of coordinate indices `j : Fin m` at which the word `w` takes the digit `z`. -/
def digitPositions (z : GaussianInt) {m : ℕ} (w : Fin m → GaussianInt) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ w j = z

/-- Definitional unfolding of `digitPositions`. -/
theorem digitPositions_def (z : GaussianInt) {m : ℕ} (w : Fin m → GaussianInt) :
    digitPositions z w = Finset.univ.filter fun j ↦ w j = z := by rfl

@[simp, grind =]
theorem mem_digitPositions {z : GaussianInt} {m : ℕ} {w : Fin m → GaussianInt} {j : Fin m} :
    j ∈ digitPositions z w ↔ w j = z := by simp [digitPositions_def]

/-- The composition vector `t ↦ (digitPositions p[t] w).card` counting occurrences of each ordered
alphabet digit `p[t]` in the word `w`. -/
def wordComposition (p : List GaussianInt) {m : ℕ} (w : Fin m → GaussianInt) :
    Fin p.length → ℕ :=
  fun t ↦ (digitPositions p[t] w).card

/-- Definitional unfolding of `wordComposition`. -/
theorem wordComposition_def (p : List GaussianInt) {m : ℕ} (w : Fin m → GaussianInt) :
    wordComposition p w = fun t ↦ (digitPositions p[t] w).card := by rfl

@[simp, grind =]
theorem wordComposition_apply (p : List GaussianInt) {m : ℕ} (w : Fin m → GaussianInt)
    (t : Fin p.length) :
    wordComposition p w t = (digitPositions p[t] w).card := by rfl

/-- Finite set of all `m`-digit words with entries drawn from the list `p`. -/
def alphabetWordFinset (p : List GaussianInt) (m : ℕ) : Finset (Fin m → GaussianInt) :=
  Fintype.piFinset fun _ : Fin m ↦ p.toFinset

/-- Definitional unfolding of `alphabetWordFinset`. -/
theorem alphabetWordFinset_def (p : List GaussianInt) (m : ℕ) :
    alphabetWordFinset p m = Fintype.piFinset fun _ : Fin m ↦ p.toFinset := by rfl

@[simp, grind =]
theorem mem_alphabetWordFinset {p : List GaussianInt} {m : ℕ} {w : Fin m → GaussianInt} :
    w ∈ alphabetWordFinset p m ↔ w ∈ alphabetWords {z | z ∈ p} m := by
  simp [alphabetWordFinset_def]

/-- Cardinality of `alphabetWordFinset p m` for a duplicate-free list `p` is `p.length ^ m`. -/
theorem card_alphabetWordFinset {p : List GaussianInt} (hp : p.Nodup) (m : ℕ) :
    (alphabetWordFinset p m).card = p.length ^ m := by
  rw [alphabetWordFinset_def, Fintype.card_piFinset_const, List.toFinset_card_of_nodup hp]

/-- The composition class (fiber) of `m`-digit words over `p` having composition `ν`. -/
def compositionFiber (p : List GaussianInt) (m : ℕ) (ν : Fin p.length → ℕ) :
    Finset (Fin m → GaussianInt) :=
  (alphabetWordFinset p m).filter fun w ↦ wordComposition p w = ν

/-- Definitional unfolding of `compositionFiber`. -/
theorem compositionFiber_def (p : List GaussianInt) (m : ℕ) (ν : Fin p.length → ℕ) :
    compositionFiber p m ν = (alphabetWordFinset p m).filter fun w ↦ wordComposition p w = ν := by
  rfl

@[simp, grind =]
theorem mem_compositionFiber {p : List GaussianInt} {m : ℕ} {ν : Fin p.length → ℕ}
    {w : Fin m → GaussianInt} :
    w ∈ compositionFiber p m ν ↔ w ∈ alphabetWords {z | z ∈ p} m ∧ wordComposition p w = ν := by
  simp [compositionFiber_def]

/-- For a duplicate-free alphabet `p` and any word `w` over `p` of length `m`, the coordinate
counts `wordComposition p w` sum to `m`. -/
theorem sum_wordComposition {p : List GaussianInt} (hp : p.Nodup) {m : ℕ}
    {w : Fin m → GaussianInt} (hw : w ∈ alphabetWords {z | z ∈ p} m) :
    ∑ t : Fin p.length, wordComposition p w t = m := by
  have hdisj : ((Finset.univ : Finset (Fin p.length)) : Set (Fin p.length)).PairwiseDisjoint
      (fun t : Fin p.length ↦ digitPositions p[t] w) := fun t₁ _ t₂ _ hne ↦
    Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ hne (Fin.ext ((hp.getElem_inj_iff).mp
      ((mem_digitPositions.mp hj₁).symm.trans (mem_digitPositions.mp hj₂))))
  have hbi : Finset.univ.biUnion (fun t : Fin p.length ↦ digitPositions p[t] w) =
      (Finset.univ : Finset (Fin m)) := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, mem_digitPositions, true_and, iff_true]
    obtain ⟨t, ht, hpt⟩ := List.mem_iff_getElem.mp (mem_alphabetWords.mp hw j)
    exact ⟨⟨t, ht⟩, hpt.symm⟩
  rw [show (∑ t : Fin p.length, wordComposition p w t) =
      (Finset.univ.biUnion fun t : Fin p.length ↦ digitPositions p[t] w).card from
      (Finset.card_biUnion hdisj).symm, hbi, Finset.card_univ, Fintype.card_fin]

/-- Every word over a duplicate-free alphabet `p` of length `m` has composition in
`Finset.piAntidiag Finset.univ m`. -/
theorem wordComposition_mem_piAntidiag {p : List GaussianInt} (hp : p.Nodup) {m : ℕ}
    {w : Fin m → GaussianInt} (hw : w ∈ alphabetWords {z | z ∈ p} m) :
    wordComposition p w ∈ Finset.piAntidiag (Finset.univ : Finset (Fin p.length)) m :=
  Finset.mem_piAntidiag.mpr ⟨sum_wordComposition hp hw, fun _ _ ↦ Finset.mem_univ _⟩

/-- The number of weak compositions of `m` into `q ≥ 1` parts is
`Nat.choose (m + q - 1) (q - 1)`. -/
theorem card_piAntidiag_fin {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    (Finset.piAntidiag (Finset.univ : Finset (Fin q)) m).card =
      Nat.choose (m + q - 1) (q - 1) := by
  rw [← Finset.map_sym_eq_piAntidiag, Finset.card_map, Finset.sym_univ, Finset.card_univ,
    Sym.card_sym_eq_choose, Fintype.card_fin,
    ← Nat.choose_symm (by omega : q - 1 ≤ m + q - 1),
    show m + q - 1 - (q - 1) = m by omega, add_comm q m]

/-- Pigeonhole bound over compositions: for any nonempty duplicate-free alphabet `p` of size
`q = p.length` and any word length `m`, some composition class has size at least
`q ^ m / Nat.choose (m + q - 1) (q - 1)`. -/
theorem exists_compositionFiber_card_ge_div_choose {p : List GaussianInt}
    (hp_ne : 0 < p.length) (hp : p.Nodup) (m : ℕ) :
    ∃ ν ∈ Finset.piAntidiag (Finset.univ : Finset (Fin p.length)) m,
      (p.length : ℝ) ^ m / (Nat.choose (m + p.length - 1) (p.length - 1) : ℝ) ≤
        ((compositionFiber p m ν).card : ℝ) := by
  let S := Finset.piAntidiag (Finset.univ : Finset (Fin p.length)) m
  have hsum : (alphabetWordFinset p m).card = ∑ ν ∈ S, (compositionFiber p m ν).card := by
    simp only [compositionFiber_def]
    exact Finset.card_eq_sum_card_fiberwise fun w hw ↦
      wordComposition_mem_piAntidiag hp (mem_alphabetWordFinset.mp hw)
  have hS_card : S.card = Nat.choose (m + p.length - 1) (p.length - 1) :=
    card_piAntidiag_fin hp_ne m
  have hchoose_pos : 0 < Nat.choose (m + p.length - 1) (p.length - 1) := Nat.choose_pos (by omega)
  obtain ⟨ν, hνS, hmax⟩ := Finset.exists_max_image S (fun ν ↦ (compositionFiber p m ν).card)
    (Finset.card_pos.mp (hS_card ▸ hchoose_pos))
  have hle : p.length ^ m ≤ S.card * (compositionFiber p m ν).card := by
    calc
      p.length ^ m = ∑ μ ∈ S, (compositionFiber p m μ).card :=
        (card_alphabetWordFinset hp m).symm.trans hsum
      _ ≤ ∑ _μ ∈ S, (compositionFiber p m ν).card := Finset.sum_le_sum fun μ hμ ↦ hmax μ hμ
      _ = S.card * (compositionFiber p m ν).card := by simp
  refine ⟨ν, hνS, ?_⟩
  rw [div_le_iff₀ (by exact_mod_cast hchoose_pos), mul_comm]
  rw [hS_card] at hle
  exact_mod_cast hle

private def indexFiber (α : Type*) [Fintype α] [DecidableEq α] {q : ℕ} (ν : Fin q → ℕ) :
    Finset (α → Fin q) :=
  Finset.univ.filter fun g ↦ ∀ t : Fin q, (Finset.univ.filter fun a ↦ g a = t).card = ν t

private def extendZeroFiber {α : Type*} [DecidableEq α] (S : Finset α) {q : ℕ}
    (g' : {a : α // a ∉ S} → Fin q) (a : α) : Fin (q + 1) :=
  if ha : a ∈ S then 0 else (g' ⟨a, ha⟩).succ

private lemma extendZeroFiber_injective {α : Type*} [DecidableEq α] (S : Finset α) {q : ℕ} :
    Function.Injective (extendZeroFiber S (q := q)) := by
  intro g₁ g₂ h
  funext ⟨a, ha⟩
  have ha_eq := congrFun h a
  simp only [extendZeroFiber, ha, ↓reduceDIte] at ha_eq
  exact Fin.succ_injective _ ha_eq

private lemma filter_extendZeroFiber_zero {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α)
    {q : ℕ} (g' : {a : α // a ∉ S} → Fin q) :
    (Finset.univ.filter fun a ↦ extendZeroFiber S g' a = 0) = S := by
  ext a
  by_cases ha : a ∈ S <;> simp [extendZeroFiber, ha, Fin.succ_ne_zero]

private lemma card_filter_extendZeroFiber_succ {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) {q : ℕ} (g' : {a : α // a ∉ S} → Fin q) (i : Fin q) :
    (Finset.univ.filter fun a ↦ extendZeroFiber S g' a = i.succ).card =
      (Finset.univ.filter fun x : {a : α // a ∉ S} ↦ g' x = i).card := by
  have himg : (Finset.univ.filter fun x : {a : α // a ∉ S} ↦ g' x = i).map
      ⟨Subtype.val, Subtype.val_injective⟩ =
      (Finset.univ.filter fun a ↦ extendZeroFiber S g' a = i.succ) := by
    ext a
    rw [Finset.mem_map, Finset.mem_filter]
    by_cases ha : a ∈ S
    · simp [extendZeroFiber, ha, (Fin.succ_ne_zero i).symm]
    · simp [extendZeroFiber, ha]
  rw [← himg, Finset.card_map]

private lemma multinomial_univ_fin_succ {q : ℕ} (ν : Fin (q + 1) → ℕ) :
    Nat.multinomial (Finset.univ : Finset (Fin (q + 1))) ν =
      (ν 0 + ∑ i : Fin q, ν i.succ).choose (ν 0) *
        Nat.multinomial (Finset.univ : Finset (Fin q)) (fun i ↦ ν i.succ) := by
  let s : Finset (Fin (q + 1)) := Finset.univ.map (Fin.succEmb q)
  have h0 : (0 : Fin (q + 1)) ∉ s := by simp [s, Fin.succ_ne_zero]
  have huniv : Finset.cons 0 s h0 = (Finset.univ : Finset (Fin (q + 1))) := by
    ext t; refine Fin.cases ?_ ?_ t <;> simp [s]
  rw [← huniv, Nat.multinomial_cons]
  have hsum : ∑ t ∈ s, ν t = ∑ i : Fin q, ν i.succ := by simp [s]
  have hmul : Nat.multinomial s ν =
      Nat.multinomial (Finset.univ : Finset (Fin q)) (fun i ↦ ν i.succ) := by
    simp [Nat.multinomial, s]
  rw [hsum, hmul]

private lemma card_indexFiber_eq_multinomial {q : ℕ} :
    ∀ (α : Type*) [Fintype α] [DecidableEq α] (ν : Fin q → ℕ),
      ∑ t : Fin q, ν t = Fintype.card α →
        (indexFiber α ν).card = Nat.multinomial Finset.univ ν := by
  induction q with
  | zero =>
    intro α _ _ ν hν
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hν
    have hf : indexFiber α ν = Finset.univ := by ext g; simp [indexFiber]
    rw [hf, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← hν, pow_zero]
    simp
  | succ q ih =>
    intro α _ _ ν hν
    let ν' : Fin q → ℕ := fun i ↦ ν i.succ
    let f0 : (α → Fin (q + 1)) → Finset α := fun g ↦ Finset.univ.filter fun a ↦ g a = 0
    have hpart : (indexFiber α ν).card =
        ∑ S ∈ (Finset.univ : Finset α).powersetCard (ν 0),
          ((indexFiber α ν).filter fun g ↦ f0 g = S).card :=
      Finset.card_eq_sum_card_fiberwise fun g hg ↦ by
        simp only [Finset.mem_coe, Finset.mem_powersetCard_univ]
        exact (Finset.mem_filter.mp hg).2 0
    have hsum_succ : ν 0 + ∑ i : Fin q, ν' i = Fintype.card α := by
      simpa [ν', Fin.sum_univ_succ] using hν
    have hfiber : ∀ S ∈ (Finset.univ : Finset α).powersetCard (ν 0),
        ((indexFiber α ν).filter fun g ↦ f0 g = S).card =
          Nat.multinomial (Finset.univ : Finset (Fin q)) ν' := by
      intro S hS
      have hScard : S.card = ν 0 := Finset.mem_powersetCard_univ.mp hS
      have himg : (indexFiber {a : α // a ∉ S} ν').image (extendZeroFiber S) =
          ((indexFiber α ν).filter fun g ↦ f0 g = S) := by
        ext g
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, indexFiber]
        constructor
        · rintro ⟨g', hg', rfl⟩
          refine ⟨fun t ↦ Fin.cases ?_ (fun i ↦ ?_) t, filter_extendZeroFiber_zero S g'⟩
          · rw [filter_extendZeroFiber_zero, hScard]
          · rw [card_filter_extendZeroFiber_succ]; exact hg' i
        · rintro ⟨hg, hgS⟩
          have hne0 : ∀ x : {a : α // a ∉ S}, g x.1 ≠ 0 := by
            intro x hx0
            have hx_in : x.1 ∈ f0 g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩
            rw [hgS] at hx_in
            exact x.2 hx_in
          let g' : {a : α // a ∉ S} → Fin q := fun x ↦ (g x.1).pred (hne0 x)
          have hext : extendZeroFiber S g' = g := by
            funext a
            by_cases ha : a ∈ S
            · have ha0 : a ∈ f0 g := hgS.symm ▸ ha
              simp [extendZeroFiber, ha, (Finset.mem_filter.mp ha0).2]
            · simp [extendZeroFiber, ha, g', Fin.succ_pred (g a) (hne0 ⟨a, ha⟩)]
          refine ⟨g', fun i ↦ ?_, hext⟩
          rw [← card_filter_extendZeroFiber_succ S g' i, hext]
          exact hg i.succ
      have hcard_compl : Fintype.card {a : α // a ∉ S} = ∑ i : Fin q, ν' i := by
        have hc1 : Fintype.card {a : α // a ∉ S} = (Finset.univ \ S).card :=
          Fintype.card_of_subtype (Finset.univ \ S) (by simp)
        have hc2 : (Finset.univ \ S).card = Fintype.card α - S.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        omega
      rw [← himg, Finset.card_image_of_injective _ (extendZeroFiber_injective S),
        ih {a : α // a ∉ S} ν' hcard_compl.symm]
    rw [hpart, Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, ← hsum_succ, smul_eq_mul, multinomial_univ_fin_succ]

/-- For a duplicate-free alphabet `p` and any composition `ν` summing to `m`, the cardinality of
`compositionFiber p m ν` equals the multinomial coefficient `Nat.multinomial Finset.univ ν`. -/
theorem card_compositionFiber_eq_multinomial {p : List GaussianInt} (hp : p.Nodup) {m : ℕ}
    {ν : Fin p.length → ℕ} (hν : ∑ t : Fin p.length, ν t = m) :
    (compositionFiber p m ν).card = Nat.multinomial Finset.univ ν := by
  let emb : (Fin m → Fin p.length) → (Fin m → GaussianInt) := fun g j ↦ p[g j]
  have hemb_inj : Function.Injective emb := fun g₁ g₂ h ↦
    funext fun j ↦ Fin.ext ((hp.getElem_inj_iff).mp (congrFun h j))
  have himg : (indexFiber (Fin m) ν).image emb = compositionFiber p m ν := by
    ext w
    simp only [Finset.mem_image, indexFiber, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_compositionFiber, mem_alphabetWords]
    constructor
    · rintro ⟨g, hg, rfl⟩
      refine ⟨fun j ↦ List.getElem_mem _, funext fun t ↦ ?_⟩
      have hpos : digitPositions p[t] (emb g) = Finset.univ.filter (fun j ↦ g j = t) := by
        ext j
        simp only [mem_digitPositions, Finset.mem_filter, Finset.mem_univ, true_and, emb]
        exact ⟨fun h ↦ Fin.ext ((hp.getElem_inj_iff).mp h),
          fun h ↦ congrArg (fun k : Fin p.length ↦ p[k]) h⟩
      rw [wordComposition_apply, hpos, hg t]
    · rintro ⟨hw, hwν⟩
      have hex : ∀ j : Fin m, ∃ t : Fin p.length, p[t] = w j := fun j ↦
        let ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp (hw j); ⟨⟨k, hk⟩, hpk⟩
      let g : Fin m → Fin p.length := fun j ↦ (hex j).choose
      have hg_spec : ∀ j : Fin m, p[g j] = w j := fun j ↦ (hex j).choose_spec
      refine ⟨g, fun t ↦ ?_, funext hg_spec⟩
      have hpos : (Finset.univ.filter fun j ↦ g j = t) = digitPositions p[t] w := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_digitPositions, ← hg_spec j]
        exact ⟨fun h ↦ congrArg (fun k : Fin p.length ↦ p[k]) h,
          fun h ↦ Fin.ext ((hp.getElem_inj_iff).mp h)⟩
      rw [hpos, ← wordComposition_apply, hwν]
  rw [← himg, Finset.card_image_of_injective _ hemb_inj,
    card_indexFiber_eq_multinomial (Fin m) ν (by simpa using hν)]

private def balancedComp (q m : ℕ) (t : Fin q) : ℕ :=
  m / q + if (t : ℕ) < m % q then 1 else 0

private lemma sum_balancedComp {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    ∑ t : Fin q, balancedComp q m t = m := by
  simp only [balancedComp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < m % q then 1 else 0) q]
  have hmod : m % q < q := Nat.mod_lt m hq
  have hfilt : ((Finset.range q).filter fun i ↦ i < m % q) = Finset.range (m % q) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [← Finset.card_filter, hfilt, Finset.card_range]
  exact Nat.div_add_mod m q

private lemma factorial_le_stirling_upper {k : ℕ} (hk : 1 ≤ k) :
    (k ! : ℝ) ≤ Real.exp 1 * √(k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_eq_add_one]
  have hseq := Stirling.stirlingSeq'_antitone (Nat.zero_le d)
  change Stirling.stirlingSeq (d + 1) ≤ Stirling.stirlingSeq 1 at hseq
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq_one, div_le_iff₀ (by positivity),
    Real.sqrt_mul (by positivity) ((d + 1 : ℕ) : ℝ)] at hseq
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  have hcancel : Real.exp 1 / √2 *
      (√2 * √((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) / Real.exp 1) ^ (d + 1)) =
      Real.exp 1 * √((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) / Real.exp 1) ^ (d + 1) := by
    field_simp [h2]
  linarith

private lemma balanced_multinomial_ge_of_le {q m : ℕ} (hq : 1 ≤ q) (hm : q ≤ m) :
    (√(2 * Real.pi) / Real.exp (2 * q)) * (q : ℝ) ^ m / (m : ℝ) ^ (((q : ℝ) - 1) / 2) ≤
      (Nat.multinomial Finset.univ (balancedComp q m) : ℝ) := by
  let ν := balancedComp q m
  have hsum : ∑ t : Fin q, ν t = m := sum_balancedComp hq m
  have hspec : (∏ t : Fin q, ((ν t)! : ℝ)) * (Nat.multinomial Finset.univ ν : ℝ) = (m ! : ℝ) := by
    have hnat := Nat.multinomial_spec (Finset.univ : Finset (Fin q)) ν
    rw [hsum] at hnat; exact_mod_cast hnat
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le hq hm)
  have hq_pos : 0 < (q : ℝ) := by exact_mod_cast hq
  let x : ℝ := (m : ℝ) / (q : ℝ)
  have hx_pos : 0 < x := div_pos hm_pos hq_pos
  have hterm : ∀ t : Fin q,
      ((ν t)! : ℝ) ≤ Real.exp 1 * √(m : ℝ) * (x ^ ν t * Real.exp ((ν t : ℝ) / x) /
        (Real.exp 1) ^ ν t) := by
    intro t
    have hdiv_pos : 1 ≤ m / q := Nat.div_pos hm hq
    have hν_pos : 1 ≤ ν t := by dsimp [ν, balancedComp]; omega
    have hν_le_m : (ν t : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t))
    have hdiv_le : (ν t : ℝ) / x ≤ Real.exp (1 / x) := by
      have h1 : (ν t : ℝ) ≤ ((m / q : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show ν t ≤ m / q + 1 by dsimp [ν, balancedComp]; split_ifs <;> omega)
      have h2 : ((m / q : ℕ) : ℝ) ≤ x := by
        rw [le_div_iff₀ hq_pos, mul_comm]; exact_mod_cast Nat.mul_div_le m q
      have hlin : (ν t : ℝ) / x ≤ 1 / x + 1 := by
        rw [div_le_iff₀ hx_pos]
        have : (1 / x + 1) * x = x + 1 := by field_simp [hx_pos.ne']; ring
        linarith
      exact hlin.trans (Real.add_one_le_exp (1 / x))
    have hpow_le : (ν t : ℝ) ^ ν t ≤ x ^ ν t * Real.exp ((ν t : ℝ) / x) := by
      have hp := pow_le_pow_left₀ (by positivity) hdiv_le (ν t)
      rw [div_pow, ← Real.exp_nat_mul, div_le_iff₀ (pow_pos hx_pos _), mul_comm _ (x ^ ν t)] at hp
      rwa [show (ν t : ℝ) * (1 / x) = (ν t : ℝ) / x by ring] at hp
    have hsqrt_le : √(ν t : ℝ) ≤ √(m : ℝ) := Real.sqrt_le_sqrt hν_le_m
    calc
      ((ν t)! : ℝ) ≤ Real.exp 1 * √(ν t : ℝ) * ((ν t : ℝ) ^ ν t / (Real.exp 1) ^ ν t) := by
        rw [← div_pow]; exact factorial_le_stirling_upper hν_pos
      _ ≤ Real.exp 1 * √(m : ℝ) *
          (x ^ ν t * Real.exp ((ν t : ℝ) / x) / (Real.exp 1) ^ ν t) := by gcongr
  have hprod_le : (∏ t : Fin q, ((ν t)! : ℝ)) ≤
      Real.exp (2 * q) * (√(m : ℝ)) ^ q * ((m : ℝ) ^ m / (q : ℝ) ^ m) / (Real.exp 1) ^ m := by
    calc
      (∏ t : Fin q, ((ν t)! : ℝ))
        ≤ ∏ t : Fin q, (Real.exp 1 * √(m : ℝ) *
            (x ^ ν t * Real.exp ((ν t : ℝ) / x) / (Real.exp 1) ^ ν t)) := by
          gcongr with t; exact hterm t
      _ = (Real.exp 1) ^ q * (√(m : ℝ)) ^ q *
            ((∏ t : Fin q, x ^ ν t) * (∏ t : Fin q, Real.exp ((ν t : ℝ) / x)) /
              (∏ t : Fin q, (Real.exp 1) ^ ν t)) := by
        simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      _ = Real.exp (2 * q) * (√(m : ℝ)) ^ q * ((m : ℝ) ^ m / (q : ℝ) ^ m) / (Real.exp 1) ^ m := by
        rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hsum, ← Real.exp_sum]
        have hsum_div : (∑ t : Fin q, (ν t : ℝ) / x) = (q : ℝ) := by
          rw [← Finset.sum_div, show (∑ t : Fin q, (ν t : ℝ)) = (m : ℝ) by exact_mod_cast hsum]
          dsimp [x]; field_simp [hm_pos.ne', hq_pos.ne']
        rw [hsum_div, ← Real.exp_nat_mul, mul_one, div_pow (m : ℝ) (q : ℝ) m]
        have hexp_add : Real.exp (q : ℝ) * Real.exp (q : ℝ) = Real.exp (2 * (q : ℝ)) := by
          rw [← Real.exp_add]; ring_nf
        calc
          Real.exp (q : ℝ) * √(m : ℝ) ^ q *
              ((m : ℝ) ^ m / (q : ℝ) ^ m * Real.exp (q : ℝ) / Real.exp 1 ^ m)
            = (Real.exp (q : ℝ) * Real.exp (q : ℝ)) * √(m : ℝ) ^ q *
                ((m : ℝ) ^ m / (q : ℝ) ^ m) / Real.exp 1 ^ m := by ring
          _ = Real.exp (2 * (q : ℝ)) * √(m : ℝ) ^ q *
                ((m : ℝ) ^ m / (q : ℝ) ^ m) / Real.exp 1 ^ m := by rw [hexp_add]
  have hsqrt_pow : √(m : ℝ) ^ q = √(m : ℝ) * (m : ℝ) ^ (((q : ℝ) - 1) / 2) := by
    conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ, mul_comm]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hm_pos),
      Nat.cast_sub hq, Nat.cast_one]
    ring_nf
  have hprod_pos : 0 < ∏ t : Fin q, ((ν t)! : ℝ) := by positivity
  refine le_of_mul_le_mul_left ?_ hprod_pos
  rw [hspec]
  calc
    (∏ t : Fin q, ((ν t)! : ℝ)) *
        (√(2 * Real.pi) / Real.exp (2 * q) * (q : ℝ) ^ m / (m : ℝ) ^ (((q : ℝ) - 1) / 2))
      ≤ (Real.exp (2 * q) * (√(m : ℝ)) ^ q * ((m : ℝ) ^ m / (q : ℝ) ^ m) / (Real.exp 1) ^ m) *
          (√(2 * Real.pi) / Real.exp (2 * q) * (q : ℝ) ^ m /
            (m : ℝ) ^ (((q : ℝ) - 1) / 2)) := by gcongr
    _ = √(2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by
      rw [hsqrt_pow, div_pow, Real.sqrt_mul (by positivity) (m : ℝ)]
      have h1 : Real.exp (2 * (q : ℝ)) ≠ 0 := by positivity
      have h2 : (q : ℝ) ^ m ≠ 0 := by positivity
      have h3 : (m : ℝ) ^ (((q : ℝ) - 1) / 2) ≠ 0 := by positivity
      have h4 : (Real.exp 1) ^ m ≠ 0 := by positivity
      field_simp [h1, h2, h3, h4]
    _ ≤ (m ! : ℝ) := Stirling.le_factorial_stirling m

/-- Stirling lower bound for the balanced composition fiber: for any nonempty duplicate-free
alphabet `p` of size `q = p.length`, there is a constant `c > 0` depending only on `q` such that
for every `m ≥ 1`, some composition `ν` summing to `m` satisfies
`c * q ^ m / m ^ ((q - 1) / 2) ≤ (compositionFiber p m ν).card`. -/
theorem exists_balanced_compositionFiber_card_ge {p : List GaussianInt}
    (hp_ne : 0 < p.length) (hp : p.Nodup) :
    ∃ c > 0, ∀ m : ℕ, 1 ≤ m →
      ∃ ν : Fin p.length → ℕ, (∑ t : Fin p.length, ν t = m) ∧
        c * (p.length : ℝ) ^ m / (m : ℝ) ^ (((p.length : ℝ) - 1) / 2) ≤
          ((compositionFiber p m ν).card : ℝ) := by
  let q := p.length
  let c : ℝ := min (√(2 * Real.pi) / Real.exp (2 * q)) (((q : ℝ) ^ q)⁻¹)
  have hq_pos : 0 < (q : ℝ) := by exact_mod_cast hp_ne
  refine ⟨c, lt_min (by positivity) (by positivity), fun m hm ↦ ?_⟩
  let ν := balancedComp q m
  have hsum : ∑ t : Fin q, ν t = m := sum_balancedComp hp_ne m
  refine ⟨ν, hsum, ?_⟩
  rw [card_compositionFiber_eq_multinomial hp hsum]
  by_cases hqm : q ≤ m
  · have hc1 : c ≤ √(2 * Real.pi) / Real.exp (2 * q) := min_le_left _ _
    exact (by gcongr : c * (q : ℝ) ^ m / (m : ℝ) ^ (((q : ℝ) - 1) / 2) ≤
      (√(2 * Real.pi) / Real.exp (2 * q)) * (q : ℝ) ^ m / (m : ℝ) ^ (((q : ℝ) - 1) / 2)).trans
      (balanced_multinomial_ge_of_le hp_ne hqm)
  · push Not at hqm
    have hc2 : c ≤ ((q : ℝ) ^ q)⁻¹ := min_le_right _ _
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hp_ne
    have hrpow : (1 : ℝ) ≤ (m : ℝ) ^ (((q : ℝ) - 1) / 2) :=
      Real.one_le_rpow (by exact_mod_cast hm) (by linarith)
    have hpow : (q : ℝ) ^ m ≤ (q : ℝ) ^ q := pow_le_pow_right₀ hq1 hqm.le
    calc
      c * (q : ℝ) ^ m / (m : ℝ) ^ (((q : ℝ) - 1) / 2)
        ≤ c * (q : ℝ) ^ m / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hrpow
      _ = c * (q : ℝ) ^ m := div_one _
      _ ≤ ((q : ℝ) ^ q)⁻¹ * (q : ℝ) ^ q := by gcongr
      _ = 1 := inv_mul_cancel₀ (by positivity)
      _ ≤ (Nat.multinomial Finset.univ ν : ℝ) := by
        exact_mod_cast Nat.multinomial_pos (Finset.univ : Finset (Fin q)) ν

end CompositionsAndStirling

/-! ### Digitwise reduction and strong peeling induction -/

section PeelingProof

/-- Digitwise reduction: if `P` is IRT-carry-free in base `β` and `a, b, c ∈ P^m` satisfy
`baseExpansion β a + i * baseExpansion β c = (1 + i) * baseExpansion β b`, then
`a j + i * c j = (1 + i) * b j` for every coordinate `j : Fin m`. -/
theorem digitwise_irt_eq {β : GaussianInt} {P : Set GaussianInt} (hcf : IsIRTCarryFree β P)
    {m : ℕ} {a b c : Fin m → GaussianInt}
    (ha : a ∈ alphabetWords P m) (hb : b ∈ alphabetWords P m) (hc : c ∈ alphabetWords P m)
    (heq : baseExpansion β a + gaussianI * baseExpansion β c =
      (1 + gaussianI) * baseExpansion β b) :
    ∀ j : Fin m, a j + gaussianI * c j = (1 + gaussianI) * b j := by
  obtain ⟨hnt, -, hcarry⟩ := isIRTCarryFree_iff.mp hcf
  have hβ : β ≠ 0 := (isNontrivialGaussian_iff.mp hnt).1
  induction m with
  | zero => intro j; exact Fin.elim0 j
  | succ m ih =>
    rw [baseExpansion_succ, baseExpansion_succ, baseExpansion_succ] at heq
    let a' : Fin m → GaussianInt := fun k ↦ a k.succ
    let b' : Fin m → GaussianInt := fun k ↦ b k.succ
    let c' : Fin m → GaussianInt := fun k ↦ c k.succ
    have hdvd : β ∣ a 0 + gaussianI * c 0 - (1 + gaussianI) * b 0 :=
      ⟨(1 + gaussianI) * baseExpansion β b' - baseExpansion β a' -
          gaussianI * baseExpansion β c', by dsimp [a', b', c']; linear_combination heq⟩
    have h0 : a 0 + gaussianI * c 0 = (1 + gaussianI) * b 0 :=
      hcarry (a 0) (mem_alphabetWords.mp ha 0) (b 0) (mem_alphabetWords.mp hb 0)
        (c 0) (mem_alphabetWords.mp hc 0) hdvd
    have hmul : β * (baseExpansion β a' + gaussianI * baseExpansion β c' -
        (1 + gaussianI) * baseExpansion β b') = 0 := by
      dsimp [a', b', c']; linear_combination heq - h0
    have htail : baseExpansion β a' + gaussianI * baseExpansion β c' =
        (1 + gaussianI) * baseExpansion β b' :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hβ)
    have ih_res := ih (mem_alphabetWords.mpr fun k ↦ mem_alphabetWords.mp ha k.succ)
      (mem_alphabetWords.mpr fun k ↦ mem_alphabetWords.mp hb k.succ)
      (mem_alphabetWords.mpr fun k ↦ mem_alphabetWords.mp hc k.succ) htail
    exact fun j ↦ Fin.cases h0 (fun k ↦ ih_res k) j

private lemma mem_peelingSuffix_of_notMem_prev {p : List GaussianInt} {m : ℕ}
    {w : Fin m → GaussianInt} (hw : w ∈ alphabetWords {z | z ∈ p} m) (t : Fin p.length)
    {j : Fin m} (hprev : ∀ s : Fin p.length, s.1 < t.1 → j ∉ digitPositions p[s] w) :
    w j ∈ peelingSuffix p t := by
  obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp (mem_alphabetWords.mp hw j)
  have htk : t.1 ≤ k := by
    by_contra hlt; push Not at hlt
    exact hprev ⟨k, hk⟩ hlt (mem_digitPositions.mpr hpk.symm)
  rw [mem_peelingSuffix, ← hpk]
  have hdrop : (p.drop t.1)[k - t.1]'(by simp; omega) = p[k] := by simp [Nat.add_sub_of_le htk]
  rw [← hdrop]
  exact List.getElem_mem _

/-- Strong peeling induction: if `p` is an IRT-peeling order and `a, b, c` are `m`-digit words with
`a, c` over `p` and identical compositions satisfying `a j + i * c j = (1 + i) * b j` at every
coordinate `j`, then `digitPositions p[t] a = digitPositions p[t] b = digitPositions p[t] c` for
every `t`. -/
theorem peeling_digitPositions_eq {p : List GaussianInt} (hpeel : IsIRTPeelingOrder p)
    {m : ℕ} {a b c : Fin m → GaussianInt}
    (ha : a ∈ alphabetWords {z | z ∈ p} m) (hc : c ∈ alphabetWords {z | z ∈ p} m)
    (hab : wordComposition p a = wordComposition p b)
    (hbc : wordComposition p b = wordComposition p c)
    (hdig : ∀ j : Fin m, a j + gaussianI * c j = (1 + gaussianI) * b j) :
    ∀ t : Fin p.length,
      digitPositions p[t] a = digitPositions p[t] b ∧
        digitPositions p[t] b = digitPositions p[t] c := by
  obtain ⟨hnodup, hstep⟩ := isIRTPeelingOrder_iff.mp hpeel
  have hind : ∀ (n : ℕ) (t : Fin p.length), t.1 = n →
      digitPositions p[t] a = digitPositions p[t] b ∧
        digitPositions p[t] b = digitPositions p[t] c := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rintro t rfl
      have hsub : ∀ j ∈ digitPositions p[t] b,
          j ∈ digitPositions p[t] a ∧ j ∈ digitPositions p[t] c := by
        intro j hjb
        have hbj : b j = p[t] := mem_digitPositions.mp hjb
        have hnot_b : ∀ s : Fin p.length, s.1 < t.1 → j ∉ digitPositions p[s] b := by
          intro s hs hjs
          have hbs : p[s] = p[t] := (mem_digitPositions.mp hjs).symm.trans hbj
          have hst : s.1 = t.1 := (hnodup.getElem_inj_iff).mp hbs
          omega
        have hnot_a : ∀ s : Fin p.length, s.1 < t.1 → j ∉ digitPositions p[s] a := by
          intro s hs; rw [(ih s.1 hs s rfl).1]; exact hnot_b s hs
        have hnot_c : ∀ s : Fin p.length, s.1 < t.1 → j ∉ digitPositions p[s] c := by
          intro s hs; rw [← (ih s.1 hs s rfl).2]; exact hnot_b s hs
        obtain ⟨haj_eq, hcj_eq⟩ := hstep t (a j) (mem_peelingSuffix_of_notMem_prev ha t hnot_a)
          (c j) (mem_peelingSuffix_of_notMem_prev hc t hnot_c) (hbj ▸ hdig j)
        exact ⟨mem_digitPositions.mpr haj_eq, mem_digitPositions.mpr hcj_eq⟩
      exact ⟨(Finset.eq_of_subset_of_card_le (fun j hj ↦ (hsub j hj).1)
          (le_of_eq (congrFun hab t))).symm,
        Finset.eq_of_subset_of_card_le (fun j hj ↦ (hsub j hj).2)
          (le_of_eq (congrFun hbc t).symm)⟩
  exact fun t ↦ hind t.1 t rfl

/-- For any IRT-carry-free alphabet `p` with IRT-peeling order `p` and any composition `ν`, the
base-`β` image `(compositionFiber p m ν).image (baseExpansion β)` is IRT-free in `GaussianInt`. -/
theorem isGaussianIRTFree_image_compositionFiber {β : GaussianInt} {p : List GaussianInt}
    (hcf : IsIRTCarryFree β {z | z ∈ p}) (hpeel : IsIRTPeelingOrder p)
    (m : ℕ) (ν : Fin p.length → ℕ) :
    IsGaussianIRTFree
      (((compositionFiber p m ν).image (baseExpansion β) : Finset GaussianInt) :
        Set GaussianInt) := by
  rw [isGaussianIRTFree_iff]
  rintro A hA B hB C hC heq
  rcases Finset.mem_image.mp hA with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hB with ⟨b, hb, rfl⟩
  rcases Finset.mem_image.mp hC with ⟨c, hc, rfl⟩
  obtain ⟨ha_mem, ha_comp⟩ := mem_compositionFiber.mp ha
  obtain ⟨hb_mem, hb_comp⟩ := mem_compositionFiber.mp hb
  obtain ⟨hc_mem, hc_comp⟩ := mem_compositionFiber.mp hc
  have hpos := peeling_digitPositions_eq hpeel ha_mem hc_mem
    (ha_comp.trans hb_comp.symm) (hb_comp.trans hc_comp.symm)
    (digitwise_irt_eq hcf ha_mem hb_mem hc_mem heq)
  have hab_w : a = b := funext fun j ↦ by
    obtain ⟨t, ht, hpt⟩ := List.mem_iff_getElem.mp (mem_alphabetWords.mp hb_mem j)
    let tFin : Fin p.length := ⟨t, ht⟩
    exact (mem_digitPositions.mp ((hpos tFin).1.symm ▸ mem_digitPositions.mpr hpt.symm)).trans hpt
  have hbc_w : b = c := funext fun j ↦ by
    obtain ⟨t, ht, hpt⟩ := List.mem_iff_getElem.mp (mem_alphabetWords.mp hb_mem j)
    let tFin : Fin p.length := ⟨t, ht⟩
    exact hpt.symm.trans
      (mem_digitPositions.mp ((hpos tFin).2 ▸ mem_digitPositions.mpr hpt.symm)).symm
  exact ⟨congrArg (baseExpansion β) hab_w, congrArg (baseExpansion β) hbc_w⟩

end PeelingProof

/-! ### Radius bound, grid embedding, and asymptotic lower bound -/

section MainConstruction

/-- Geometric-series upper bound on the complex modulus of `baseExpansion β w`: if `1 < ‖(β : ℂ)‖`
and every digit satisfies `‖(w j : ℂ)‖ ≤ M`, then
`‖(baseExpansion β w : ℂ)‖ ≤ M * (‖(β : ℂ)‖ ^ m - 1) / (‖(β : ℂ)‖ - 1)`. -/
theorem norm_baseExpansion_le {β : GaussianInt} (hβ : 1 < ‖(β : ℂ)‖) {M : ℝ}
    {m : ℕ} {w : Fin m → GaussianInt} (hw : ∀ j : Fin m, ‖(w j : ℂ)‖ ≤ M) :
    ‖(baseExpansion β w : ℂ)‖ ≤ M * (‖(β : ℂ)‖ ^ m - 1) / (‖(β : ℂ)‖ - 1) := by
  have hcast : (baseExpansion β w : ℂ) = ∑ j : Fin m, (w j : ℂ) * (β : ℂ) ^ (j : ℕ) := by
    rw [baseExpansion_def]; simp [map_sum]
  calc
    ‖(baseExpansion β w : ℂ)‖ = ‖∑ j : Fin m, (w j : ℂ) * (β : ℂ) ^ (j : ℕ)‖ := by rw [hcast]
    _ ≤ ∑ j : Fin m, ‖(w j : ℂ) * (β : ℂ) ^ (j : ℕ)‖ := norm_sum_le _ _
    _ = ∑ j : Fin m, ‖(w j : ℂ)‖ * ‖(β : ℂ)‖ ^ (j : ℕ) := by simp [norm_pow]
    _ ≤ ∑ j : Fin m, M * ‖(β : ℂ)‖ ^ (j : ℕ) := by gcongr with j; exact hw j
    _ = M * ∑ j ∈ Finset.range m, ‖(β : ℂ)‖ ^ j := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦ ‖(β : ℂ)‖ ^ j) m]
    _ = M * (‖(β : ℂ)‖ ^ m - 1) / (‖(β : ℂ)‖ - 1) := by
      rw [geom_sum_eq (by linarith) m, mul_div_assoc]

private lemma card_le_maxIRTFreeCard_of_norm_le {A : Finset GaussianInt}
    (hA : IsGaussianIRTFree (A : Set GaussianInt)) {R : ℝ} (hR : 1 ≤ R)
    (hbound : ∀ z ∈ A, ‖(z : ℂ)‖ ≤ R) {n : ℕ} (hn : 5 * R ≤ (n : ℝ)) :
    A.card ≤ maxIRTFreeCard n := by
  let B : ℕ := Nat.ceil R
  have hleB : R ≤ (B : ℝ) := Nat.le_ceil R
  have hBlt : (B : ℝ) < R + 1 := Nat.ceil_lt_add_one (by linarith)
  have h2B1_lt : ((2 * B + 1 : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
  have hbox : ∀ z ∈ A, -(B : ℤ) ≤ z.re ∧ z.re < -(B : ℤ) + (2 * B + 1 : ℕ) ∧
      -(B : ℤ) ≤ z.im ∧ z.im < -(B : ℤ) + (2 * B + 1 : ℕ) := by
    intro z hz
    have hre := abs_le.mp (show |(z.re : ℝ)| ≤ B from GaussianInt.intCast_re z ▸
      (Complex.abs_re_le_norm (z : ℂ)).trans ((hbound z hz).trans hleB))
    have him := abs_le.mp (show |(z.im : ℝ)| ≤ B from GaussianInt.intCast_im z ▸
      (Complex.abs_im_le_norm (z : ℂ)).trans ((hbound z hz).trans hleB))
    have hre1 : -(B : ℤ) ≤ z.re := by exact_mod_cast hre.1
    have hre2 : z.re ≤ (B : ℤ) := by exact_mod_cast hre.2
    have him1 : -(B : ℤ) ≤ z.im := by exact_mod_cast him.1
    have him2 : z.im ≤ (B : ℤ) := by exact_mod_cast him.2
    exact ⟨hre1, by omega, him1, by omega⟩
  exact (card_le_maxIRTFreeCard_of_gaussian_box hA (-(B : ℤ)) (-(B : ℤ)) hbox).trans
    (maxIRTFreeCard_mono (le_of_lt (by exact_mod_cast h2B1_lt)))

/-- General Salem--Spencer peeling set construction: for any nontrivial base `β` and nonempty
IRT-carry-free alphabet `p` equipped with an IRT-peeling order, there exist constants `K > 0` and
`c > 0` such that for every `m ≥ 1`, there is an IRT-free finite subset `A ⊆ GaussianInt` inside
the disk of radius `K * ‖(β : ℂ)‖ ^ m` with cardinality at least
`c * p.length ^ m / m ^ ((p.length - 1) / 2)`. -/
theorem general_construction_set {β : GaussianInt} {p : List GaussianInt}
    (hp_ne : 0 < p.length) (hcf : IsIRTCarryFree β {z | z ∈ p}) (hpeel : IsIRTPeelingOrder p) :
    ∃ K > 0, ∃ c > 0, ∀ m : ℕ, 1 ≤ m →
      ∃ A : Finset GaussianInt,
        IsGaussianIRTFree (A : Set GaussianInt) ∧
        (∀ z ∈ A, ‖(z : ℂ)‖ ≤ K * ‖(β : ℂ)‖ ^ m) ∧
        c * (p.length : ℝ) ^ m / (m : ℝ) ^ (((p.length : ℝ) - 1) / 2) ≤ (A.card : ℝ) := by
  have hb1 : 1 < ‖(β : ℂ)‖ :=
    isNontrivialGaussian_iff_one_lt_complex_norm.mp (isIRTCarryFree_iff.mp hcf).1
  have hp_fin_ne : p.toFinset.Nonempty := ⟨p[0], List.mem_toFinset.mpr (List.getElem_mem _)⟩
  let M : ℝ := p.toFinset.sup' hp_fin_ne fun z : GaussianInt ↦ ‖(z : ℂ)‖
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans
    (Finset.le_sup' (fun z : GaussianInt ↦ ‖(z : ℂ)‖) hp_fin_ne.choose_spec)
  let K : ℝ := (M + 1) / (‖(β : ℂ)‖ - 1)
  obtain ⟨c, hc_pos, hstirl⟩ :=
    exists_balanced_compositionFiber_card_ge hp_ne (isIRTPeelingOrder_iff.mp hpeel).1
  refine ⟨K, div_pos (by linarith) (by linarith), c, hc_pos, fun m hm ↦ ?_⟩
  obtain ⟨ν, _, hcard_ν⟩ := hstirl m hm
  let W := compositionFiber p m ν
  let A := W.image (baseExpansion β)
  have hA_card : A.card = W.card := Finset.card_image_of_injOn
    ((hcf.injOn_baseExpansion m).mono fun w hw ↦ (mem_compositionFiber.mp hw).1)
  refine ⟨A, isGaussianIRTFree_image_compositionFiber hcf hpeel m ν,
    fun z hz ↦ ?_, by rwa [hA_card]⟩
  rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
  have hw_norm : ∀ j : Fin m, ‖(w j : ℂ)‖ ≤ M := fun j ↦
    Finset.le_sup' (fun u : GaussianInt ↦ ‖(u : ℂ)‖)
      (List.mem_toFinset.mpr (mem_alphabetWords.mp (mem_compositionFiber.mp hw).1 j))
  have hb_pow_pos : 0 < ‖(β : ℂ)‖ ^ m := by positivity
  calc
    ‖(baseExpansion β w : ℂ)‖ ≤ M * (‖(β : ℂ)‖ ^ m - 1) / (‖(β : ℂ)‖ - 1) :=
      norm_baseExpansion_le hb1 hw_norm
    _ ≤ (M + 1) * ‖(β : ℂ)‖ ^ m / (‖(β : ℂ)‖ - 1) :=
      div_le_div_of_nonneg_right (by nlinarith) (by linarith)
    _ = K * ‖(β : ℂ)‖ ^ m := by dsimp [K]; ring

/-- Asymptotic grid lower bound from the general Salem--Spencer peeling construction: for any
nontrivial base `β` and nonempty IRT-carry-free alphabet `p` equipped with an IRT-peeling order,
there exists `C > 0` such that for every integer `n ≥ 2`,
`C * n ^ (log p.length / log ‖(β : ℂ)‖) / (log n) ^ ((p.length - 1) / 2) ≤ maxIRTFreeCard n`. -/
theorem general_construction_asymptotic {β : GaussianInt} {p : List GaussianInt}
    (hp_ne : 0 < p.length) (hcf : IsIRTCarryFree β {z | z ∈ p}) (hpeel : IsIRTPeelingOrder p) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      C * (n : ℝ) ^ (Real.log (p.length : ℝ) / Real.log ‖(β : ℂ)‖) /
        (Real.log (n : ℝ)) ^ (((p.length : ℝ) - 1) / 2) ≤ (maxIRTFreeCard n : ℝ) := by
  obtain ⟨K₀, hK₀_pos, c, hc_pos, hset⟩ := general_construction_set hp_ne hcf hpeel
  let b : ℝ := ‖(β : ℂ)‖
  have hb1 : 1 < b :=
    isNontrivialGaussian_iff_one_lt_complex_norm.mp (isIRTCarryFree_iff.mp hcf).1
  have hb_pos : 0 < b := by linarith
  have hlogb_pos : 0 < Real.log b := Real.log_pos hb1
  let q : ℕ := p.length
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hp_ne
  have hq_pos : 0 < (q : ℝ) := by linarith
  have hlogq_nonneg : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
  let α : ℝ := Real.log (q : ℝ) / Real.log b
  have hα_nonneg : 0 ≤ α := div_nonneg hlogq_nonneg (le_of_lt hlogb_pos)
  let γ : ℝ := ((q : ℝ) - 1) / 2
  have hγ_nonneg : 0 ≤ γ := by dsimp [γ]; linarith
  let K : ℝ := K₀ + 1
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  let K₁ : ℝ := 5 * K
  have hK₁_gt1 : 1 < K₁ := by dsimp [K₁]; linarith
  have hK₁_pos : 0 < K₁ := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_small : ℝ := (Real.log 2) ^ γ / (K₁ * b) ^ α
  let C_large : ℝ := c * Real.exp (-(α * Real.log K₁ + Real.log (q : ℝ))) /
      ((Real.log b)⁻¹) ^ γ
  let C : ℝ := min C_small C_large
  have hC_pos : 0 < C := by
    dsimp [C, C_small, C_large]; exact lt_min (by positivity) (by positivity)
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hn)
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2_pos hlogn_ge
  by_cases hlarge : K₁ * b ≤ (n : ℝ)
  · have hb_le_div : b ≤ (n : ℝ) / K₁ := (le_div_iff₀ hK₁_pos).mpr (by linarith)
    let x : ℝ := Real.log ((n : ℝ) / K₁) / Real.log b
    have hx_ge1 : (1 : ℝ) ≤ x :=
      (one_le_div hlogb_pos).mpr (Real.log_le_log hb_pos hb_le_div)
    let m : ℕ := Nat.floor x
    have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hx_ge1)
    have hm_le_x : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hx_lt_m1 : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
    obtain ⟨A, hA_irt, hA_norm, hA_card⟩ := hset m hm1
    have hR_ge1 : 1 ≤ K * b ^ m :=
      one_le_mul_of_one_le_of_one_le hK1 (one_le_pow₀ (le_of_lt hb1))
    have hA_norm' : ∀ z ∈ A, ‖(z : ℂ)‖ ≤ K * b ^ m := fun z hz ↦
      (hA_norm z hz).trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by positivity))
    have h5R_le : 5 * (K * b ^ m) ≤ (n : ℝ) := by
      have hexp := Real.exp_le_exp.mpr ((le_div_iff₀ hlogb_pos).mp hm_le_x)
      rw [Real.exp_log (div_pos hn_pos hK₁_pos)] at hexp
      have hpow_eq : b ^ m = Real.exp ((m : ℝ) * Real.log b) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hb_pos, mul_comm]
      rw [← hpow_eq, le_div_iff₀ hK₁_pos] at hexp
      dsimp [K₁] at hexp; linarith
    have hcard_le_F : (A.card : ℝ) ≤ (maxIRTFreeCard n : ℝ) := by
      exact_mod_cast card_le_maxIRTFreeCard_of_norm_le hA_irt hR_ge1 hA_norm' h5R_le
    have hm_rpow_le : (m : ℝ) ^ γ ≤ ((Real.log b)⁻¹) ^ γ * (Real.log (n : ℝ)) ^ γ := by
      have hlog_div_le : Real.log ((n : ℝ) / K₁) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (div_pos hn_pos hK₁_pos) (div_le_self (le_of_lt hn_pos) (le_of_lt hK₁_gt1))
      have hm_le_logn : (m : ℝ) ≤ (Real.log b)⁻¹ * Real.log (n : ℝ) :=
        hm_le_x.trans ((div_le_div_of_nonneg_right hlog_div_le (by positivity)).trans_eq (by ring))
      exact (Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le_logn hγ_nonneg).trans_eq
        (Real.mul_rpow (by positivity) (by positivity))
    have hqm_ge : (n : ℝ) ^ α * Real.exp (-(α * Real.log K₁ + Real.log (q : ℝ))) ≤
        (q : ℝ) ^ m := by
      have hlin : (x - 1) * Real.log (q : ℝ) ≤ (m : ℝ) * Real.log (q : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hlogq_nonneg
      have hx_logq : (x - 1) * Real.log (q : ℝ) =
          Real.log (n : ℝ) * α - (α * Real.log K₁ + Real.log (q : ℝ)) := by
        dsimp [x, α]; rw [Real.log_div hn_pos.ne' hK₁_pos.ne']; ring
      rw [hx_logq] at hlin
      have hexp := Real.exp_le_exp.mpr hlin
      rwa [sub_eq_add_neg, Real.exp_add, ← Real.rpow_def_of_pos hn_pos,
        mul_comm (m : ℝ), ← Real.rpow_def_of_pos hq_pos, Real.rpow_natCast] at hexp
    have hC_le : C ≤ C_large := min_le_right _ _
    calc
      C * (n : ℝ) ^ α / (Real.log (n : ℝ)) ^ γ
        ≤ C_large * (n : ℝ) ^ α / (Real.log (n : ℝ)) ^ γ := by gcongr
      _ = c * ((n : ℝ) ^ α * Real.exp (-(α * Real.log K₁ + Real.log (q : ℝ)))) /
            (((Real.log b)⁻¹) ^ γ * (Real.log (n : ℝ)) ^ γ) := by dsimp [C_large]; ring
      _ ≤ c * (q : ℝ) ^ m / (m : ℝ) ^ γ :=
        div_le_div₀ (by positivity) (by gcongr) (by positivity) hm_rpow_le
      _ ≤ (A.card : ℝ) := hA_card
      _ ≤ (maxIRTFreeCard n : ℝ) := hcard_le_F
  · push Not at hlarge
    have hC_le : C ≤ C_small := min_le_left _ _
    have hn_rpow_le : (n : ℝ) ^ α ≤ (K₁ * b) ^ α :=
      Real.rpow_le_rpow (le_of_lt hn_pos) (le_of_lt hlarge) hα_nonneg
    have hlog_rpow_ge : (Real.log 2) ^ γ ≤ (Real.log (n : ℝ)) ^ γ :=
      Real.rpow_le_rpow (le_of_lt hlog2_pos) hlogn_ge hγ_nonneg
    calc
      C * (n : ℝ) ^ α / (Real.log (n : ℝ)) ^ γ
        ≤ C_small * (K₁ * b) ^ α / (Real.log 2) ^ γ :=
          div_le_div₀ (by positivity)
            (mul_le_mul hC_le hn_rpow_le (by positivity) (by positivity))
            (by positivity) hlog_rpow_ge
      _ = 1 := by
        dsimp [C_small]
        have h1 : (K₁ * b) ^ α ≠ 0 := by positivity
        have h2 : (Real.log 2) ^ γ ≠ 0 := by positivity
        field_simp [h1, h2]
      _ ≤ (maxIRTFreeCard n : ℝ) := by
        exact_mod_cast one_le_maxIRTFreeCard (by omega : 1 ≤ n)

end MainConstruction

end Papers.arxiv_2607_22828
