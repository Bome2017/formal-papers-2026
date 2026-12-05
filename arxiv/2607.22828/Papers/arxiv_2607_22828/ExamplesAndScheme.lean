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

public import Papers.arxiv_2607_22828.Defs
public import Papers.arxiv_2607_22828.CarryFreeDiamond

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Examples, Forbidden Configurations, and the Staircase Scheme (`arXiv:2607.22828v1`)

This module formalizes the residue-system cardinality bound, concrete examples, square-free
forbidden configurations, and the staircase construction family from Sections 2 and 3 of Gyula
Károlyi and József Solymosi (`arXiv:2607.22828v1`) under standard Lean axioms:

1. **Residue-system cardinality bound and non-carry-free examples**: every finite partial residue
   system modulo a nonzero $\beta \in \mathbb{Z}[i]$ has size at most $N(\beta)$
   (`card_le_norm_of_isPartialResidueSystem`), while $\{0, 1, 2\}$ is a partial residue system
   modulo both $2 + i$ and $2 + 2i$ that fails `IsIRTCarryFree` in both bases.
2. **First nontrivial alphabet**: in base $\beta = 2 + 2i$ (`example1Base`), the alphabet
   $\{0, 1, i\}$ with ordering $[1, 0, i]$ (`example1Order`) is IRT-carry-free and IRT-peeling,
   admits exactly four IRT-peeling permutations (`example1PeelingOrders`), and gives exponent
   $2 \log 3 / (3 \log 2) > 1$.
3. **Squares and the 8-point square-free configuration**: no sequence containing the four vertices
   of a nondegenerate square (`IsGaussianSquare`) admits an IRT-peeling order
   (`not_isIRTPeelingOrder_of_square`). The 8-point configuration `squareFreeEight` is square-free,
   has every point as the right-angle vertex of a nondegenerate IRT within `squareFreeEight`,
   admits no IRT-peeling permutation, yet becomes peelable after erasing any single point.
4. **Staircase family and optimality at $k = 5$**: for every $k \ge 1$, `staircaseOrder k` of
   length $2k$ in base $\beta = (k + 1) + k i$ (`staircaseBase k`) is IRT-carry-free and
   IRT-peeling; specializing to $k = 5$ gives `example2Base` and `example2Order`, and the exponent
   $\log(4k^2) / \log(2k^2 + 2k + 1)$ is uniquely maximized over $k \ge 1$ at $k = 5$.

## Main declarations

* `card_le_norm_of_isPartialResidueSystem`, `not_isIRTCarryFree_zero_one_two_two_one`,
  `not_isIRTCarryFree_zero_one_two_two_two`.
* `example1Base`, `example1Order`, `isIRTCarryFree_example1`, `isIRTPeelingOrder_example1Order`,
  `isIRTPeelingOrder_perm_example1_iff`, `example1_exponent_eq`, `one_lt_example1_exponent`.
* `IsGaussianSquare`, `not_isIRTPeelingOrder_of_square`, `squareFreeEight`,
  `not_isGaussianSquare_of_mem_squareFreeEight`, `not_isIRTPeelingOrder_of_perm_squareFreeEight`,
  `exists_perm_isIRTPeelingOrder_erase_squareFreeEight`.
* `staircaseBase`, `staircaseOrder`, `isIRTCarryFree_staircase`, `isIRTPeelingOrder_staircaseOrder`,
  `example2Base`, `example2Order`, `staircase_exponent_le_max`, `staircase_exponent_eq_max_iff`.

## Source correspondence

* `main.tex` (`arXiv:2607.22828v1`): Section 2 residue bound and
  non-examples, Example `\ref{ex:1stnontrivial}`, Remark `\ref{rem:squarefree}`, Figure
  `\ref{fig:squarefree}`, Example `\ref{ex:2ndnontrivial}`, and Remark `\ref{rem:limit}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_22828

open Finset

/-! ### Partial residue system cardinality bound and non-carry-free examples -/

section ResidueBoundAndNonExamples

private lemma emod_toNat_lt {z m : ℤ} {n : ℕ} (hm : 0 < m) (hmn : (n : ℤ) = m) :
    (z % m).toNat < n := by
  have hlt := Int.emod_lt_of_pos z hm
  have hnn := Int.emod_nonneg z (ne_of_gt hm)
  omega

/-- Any finite partial system of residues `P` modulo a nonzero Gaussian integer `β` has cardinality
at most `N(β) = β.norm.natAbs`. -/
theorem card_le_norm_of_isPartialResidueSystem {β : GaussianInt} (hβ : β ≠ 0)
    {P : Finset GaussianInt} (hP : IsPartialResidueSystem β (P : Set GaussianInt)) :
    P.card ≤ β.norm.natAbs := by
  let d : ℕ := Int.gcd β.re β.im
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by
    rcases Int.gcd_eq_zero_iff.mp hd0 with ⟨hre, him⟩
    exact hβ (by ext <;> simp [hre, him])
  have hdZ_pos : (0 : ℤ) < d := Nat.cast_pos.mpr hd_pos
  have hdZ_ne : (d : ℤ) ≠ 0 := ne_of_gt hdZ_pos
  let p : ℤ := β.re / d
  let q : ℤ := β.im / d
  have hp : (d : ℤ) * p = β.re := Int.mul_ediv_cancel' (Int.gcd_dvd_left β.re β.im)
  have hq : (d : ℤ) * q = β.im := Int.mul_ediv_cancel' (Int.gcd_dvd_right β.re β.im)
  let u : ℤ := Int.gcdA β.re β.im
  let v : ℤ := Int.gcdB β.re β.im
  have hbez : p * u + q * v = 1 := by
    have hg : (d : ℤ) = β.re * u + β.im * v := Int.gcd_eq_gcd_ab β.re β.im
    refine mul_left_cancel₀ hdZ_ne ?_
    calc (d : ℤ) * (p * u + q * v) = ((d : ℤ) * p) * u + ((d : ℤ) * q) * v := by ring
      _ = β.re * u + β.im * v := by rw [hp, hq]
      _ = (d : ℤ) * 1 := by linarith
  let M : ℤ := p ^ 2 + q ^ 2
  have hM_pos : 0 < M := by
    by_contra hle; push Not at hle
    have hp0 : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    have hq0 : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    rw [hp0, hq0] at hbez; norm_num at hbez
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  let N₀ : ℕ := M.natAbs
  have hN₀_cast : (N₀ : ℤ) = M := Int.natAbs_of_nonneg (le_of_lt hM_pos)
  have hnorm_eq : β.norm.natAbs = d * d * N₀ := by
    have hnormZ : β.norm = ((d * d * N₀ : ℕ) : ℤ) := by
      rw [Zsqrtd.norm_def, ← hp, ← hq]; push_cast; rw [hN₀_cast]; dsimp only [M]; ring
    rw [hnormZ, Int.natAbs_natCast]
  let f : GaussianInt → Fin d × Fin d × Fin N₀ := fun z ↦
    (⟨(z.re % d).toNat, emod_toNat_lt hdZ_pos rfl⟩,
     ⟨(z.im % d).toNat, emod_toNat_lt hdZ_pos rfl⟩,
     ⟨((p * (z.re / d) + q * (z.im / d)) % M).toNat, emod_toNat_lt hM_pos hN₀_cast⟩)
  have hinj : Set.InjOn f (P : Set GaussianInt) := by
    intro a ha b hb hfab
    have h1nat : (a.re % d).toNat = (b.re % d).toNat := congrArg (fun t ↦ t.1.val) hfab
    have h2nat : (a.im % d).toNat = (b.im % d).toNat := congrArg (fun t ↦ t.2.1.val) hfab
    set A : ℤ := p * (a.re / d) + q * (a.im / d)
    set B : ℤ := p * (b.re / d) + q * (b.im / d)
    have h3nat : (A % M).toNat = (B % M).toNat := congrArg (fun t ↦ t.2.2.val) hfab
    have h1 : a.re % d = b.re % d := by
      have := Int.emod_nonneg a.re hdZ_ne; have := Int.emod_nonneg b.re hdZ_ne; omega
    have h2 : a.im % d = b.im % d := by
      have := Int.emod_nonneg a.im hdZ_ne; have := Int.emod_nonneg b.im hdZ_ne; omega
    have h3 : A % M = B % M := by
      have := Int.emod_nonneg A hM_ne; have := Int.emod_nonneg B hM_ne; omega
    let x : ℤ := a.re / d - b.re / d
    let y : ℤ := a.im / d - b.im / d
    have hx : a.re - b.re = (d : ℤ) * x := by
      have := Int.mul_ediv_add_emod a.re d; have := Int.mul_ediv_add_emod b.re d
      dsimp only [x]; linarith
    have hy : a.im - b.im = (d : ℤ) * y := by
      have := Int.mul_ediv_add_emod a.im d; have := Int.mul_ediv_add_emod b.im d
      dsimp only [y]; linarith
    let k : ℤ := A / M - B / M
    have hk : p * x + q * y = M * k := by
      have := Int.mul_ediv_add_emod A M; have := Int.mul_ediv_add_emod B M
      calc p * x + q * y = A - B := by dsimp only [A, B, x, y]; ring
        _ = M * k := by dsimp only [k]; linarith
    let m : ℤ := u * (y - q * k) + v * (p * k - x)
    have hm : p * y - q * x = M * m := by
      calc p * y - q * x = (p * u + q * v) * (p * y - q * x) := by rw [hbez, one_mul]
        _ = u * ((p ^ 2 + q ^ 2) * y - q * (p * x + q * y)) +
              v * (p * (p * x + q * y) - (p ^ 2 + q ^ 2) * x) := by ring
        _ = M * m := by dsimp only [M, m]; rw [hk]; ring
    have hkx : p * k - q * m = x := mul_left_cancel₀ hM_ne (by
      calc M * (p * k - q * m) = p * (M * k) - q * (M * m) := by ring
        _ = p * (p * x + q * y) - q * (p * y - q * x) := by rw [← hk, ← hm]
        _ = M * x := by dsimp only [M]; ring)
    have hmy : p * m + q * k = y := mul_left_cancel₀ hM_ne (by
      calc M * (p * m + q * k) = p * (M * m) + q * (M * k) := by ring
        _ = p * (p * y - q * x) + q * (p * x + q * y) := by rw [← hm, ← hk]
        _ = M * y := by dsimp only [M]; ring)
    have hdvd : β ∣ a - b := ⟨⟨k, m⟩, by
      ext <;> simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_mul, Zsqrtd.im_mul]
      · rw [hx, ← hkx, ← hp, ← hq]; ring
      · rw [hy, ← hmy, ← hp, ← hq]; ring⟩
    by_contra hne
    exact (isPartialResidueSystem_iff.mp hP) a ha b hb hne hdvd
  calc P.card = (P.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin d × Fin d × Fin N₀) := Finset.card_le_univ _
    _ = d * d * N₀ := by simp [Nat.mul_assoc]
    _ = β.norm.natAbs := hnorm_eq.symm

private lemma not_dvd_of_norm_lt {β z : GaussianInt} (hz : z ≠ 0) (hlt : z.norm < β.norm) :
    ¬ (β ∣ z) := by
  rintro ⟨q, rfl⟩
  have hq1 : 1 ≤ q.norm := GaussianInt.norm_pos.mpr (right_ne_zero_of_mul hz)
  have hβ0 : 0 ≤ β.norm := GaussianInt.norm_nonneg β
  rw [Zsqrtd.norm_mul] at hlt; nlinarith

/-- `{0, 1, 2}` is a partial system of residues modulo `2 + i`. -/
theorem isPartialResidueSystem_zero_one_two_two_one :
    IsPartialResidueSystem ⟨2, 1⟩ ({0, 1, 2} : Set GaussianInt) := by
  rw [isPartialResidueSystem_iff]
  intro a ha b hb hne
  apply not_dvd_of_norm_lt (sub_ne_zero.mpr hne)
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact False.elim (hne rfl) | decide

/-- `{0, 1, 2}` is a partial system of residues modulo `2 + 2i`. -/
theorem isPartialResidueSystem_zero_one_two_two_two :
    IsPartialResidueSystem ⟨2, 2⟩ ({0, 1, 2} : Set GaussianInt) := by
  rw [isPartialResidueSystem_iff]
  intro a ha b hb hne
  apply not_dvd_of_norm_lt (sub_ne_zero.mpr hne)
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact False.elim (hne rfl) | decide

/-- `{0, 1, 2}` is not IRT-carry-free in base `2 + i`, witnessed by `a = 0, b = 2, c = 1`. -/
theorem not_isIRTCarryFree_zero_one_two_two_one :
    ¬ IsIRTCarryFree ⟨2, 1⟩ ({0, 1, 2} : Set GaussianInt) := by
  rw [isIRTCarryFree_iff]
  rintro ⟨-, -, hcf⟩
  have hdvd : (⟨2, 1⟩ : GaussianInt) ∣ (0 : GaussianInt) + gaussianI * 1 - (1 + gaussianI) * 2 :=
    ⟨-1, by rw [gaussianI_def]; decide⟩
  have heq := hcf 0 (by simp) 2 (by simp) 1 (by simp) hdvd
  rw [gaussianI_def] at heq; exact absurd heq (by decide)

/-- `{0, 1, 2}` is not IRT-carry-free in base `2 + 2i`, witnessed by `a = 0, b = 2, c = 0`. -/
theorem not_isIRTCarryFree_zero_one_two_two_two :
    ¬ IsIRTCarryFree ⟨2, 2⟩ ({0, 1, 2} : Set GaussianInt) := by
  rw [isIRTCarryFree_iff]
  rintro ⟨-, -, hcf⟩
  have hdvd : (⟨2, 2⟩ : GaussianInt) ∣ (0 : GaussianInt) + gaussianI * 0 - (1 + gaussianI) * 2 :=
    ⟨-1, by rw [gaussianI_def]; decide⟩
  have heq := hcf 0 (by simp) 2 (by simp) 0 (by simp) hdvd
  rw [gaussianI_def] at heq; exact absurd heq (by decide)

end ResidueBoundAndNonExamples

/-! ### Inductive characterization of peeling orders and first nontrivial alphabet -/

section FirstExample

private lemma isIRTPeelingOrder_nil : IsIRTPeelingOrder [] := by
  rw [isIRTPeelingOrder_iff]; exact ⟨List.nodup_nil, fun t ↦ Fin.elim0 t⟩

private lemma isIRTPeelingOrder_cons_iff {x : GaussianInt} {xs : List GaussianInt} :
    IsIRTPeelingOrder (x :: xs) ↔
      x ∉ xs ∧
        (∀ a ∈ x :: xs, ∀ c ∈ x :: xs,
          a + gaussianI * c = (1 + gaussianI) * x → a = x ∧ c = x) ∧
        IsIRTPeelingOrder xs := by
  rw [isIRTPeelingOrder_iff, isIRTPeelingOrder_iff, List.nodup_cons]
  constructor
  · rintro ⟨⟨hx, hnd⟩, hpeel⟩
    refine ⟨hx, fun a ha c hc heq ↦ ?_, hnd, fun t a ha c hc heq ↦ ?_⟩
    · simpa using hpeel ⟨0, by simp⟩ a (by simpa [mem_peelingSuffix] using ha)
        c (by simpa [mem_peelingSuffix] using hc) (by simpa using heq)
    · simpa using hpeel ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩
        a (by simpa [mem_peelingSuffix] using ha)
        c (by simpa [mem_peelingSuffix] using hc) (by simpa using heq)
  · rintro ⟨hx, hhead, hnd, htail⟩
    refine ⟨⟨hx, hnd⟩, fun t a ha c hc heq ↦ ?_⟩
    rcases t with ⟨_ | s, hs⟩
    · exact hhead a (by simpa [mem_peelingSuffix] using ha)
        c (by simpa [mem_peelingSuffix] using hc) (by simpa using heq)
    · exact htail ⟨s, Nat.lt_of_succ_lt_succ hs⟩
        a (by simpa [mem_peelingSuffix] using ha)
        c (by simpa [mem_peelingSuffix] using hc) (by simpa using heq)

private def isIRTPeelingOrderBool : List GaussianInt → Bool
  | [] => true
  | x :: xs =>
    (!xs.contains x) &&
      (x :: xs).all (fun a ↦ (x :: xs).all (fun c ↦
        if a + (⟨0, 1⟩ : GaussianInt) * c = (⟨1, 1⟩ : GaussianInt) * x then
          decide (a = x ∧ c = x)
        else true)) &&
      isIRTPeelingOrderBool xs

private lemma isIRTPeelingOrderBool_eq_true_iff (p : List GaussianInt) :
    isIRTPeelingOrderBool p = true ↔ IsIRTPeelingOrder p := by
  have h1i : (1 + gaussianI : GaussianInt) = ⟨1, 1⟩ := by rw [gaussianI_def]; decide
  induction p with
  | nil => simp only [isIRTPeelingOrderBool, true_iff]; exact isIRTPeelingOrder_nil
  | cons x xs ih =>
    rw [isIRTPeelingOrder_cons_iff, h1i, gaussianI_def]
    simp only [isIRTPeelingOrderBool, Bool.and_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not, List.all_eq_true, ih, and_assoc]
    refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun h a ha c hc heq ↦ ?_,
      fun h a ha c hc ↦ ?_⟩
    · have h1 := h a ha c hc
      rw [ite_eq_left_iff.mpr fun hne ↦ absurd heq hne, decide_eq_true_iff] at h1
      exact h1
    · split_ifs with heq
      · exact decide_eq_true (h a ha c hc heq)
      · rfl

/-- Base `β = 2 + 2i` for the three-digit construction. -/
def example1Base : GaussianInt := ⟨2, 2⟩

/-- Definitional unfolding of `example1Base`. -/
theorem example1Base_def : example1Base = ⟨2, 2⟩ := by rfl

/-- Real part of `example1Base`. -/
@[simp, grind =] theorem example1Base_re : example1Base.re = 2 := by rfl

/-- Imaginary part of `example1Base`. -/
@[simp, grind =] theorem example1Base_im : example1Base.im = 2 := by rfl

/-- Algebraic norm of `example1Base` is `8`. -/
theorem norm_example1Base : example1Base.norm = 8 := by
  rw [example1Base_def, Zsqrtd.norm_def]; norm_num

/-- Ordered three-digit alphabet `[1, 0, i]` in base `2 + 2i`. -/
def example1Order : List GaussianInt := [1, 0, gaussianI]

/-- Definitional unfolding of `example1Order`. -/
theorem example1Order_def : example1Order = [1, 0, gaussianI] := by rfl

/-- Length of `example1Order` is `3`. -/
@[simp, grind =] theorem length_example1Order : example1Order.length = 3 := by
  rw [example1Order_def]; rfl

/-- Within `{1, 0, i}`, the only nondegenerate solution to `a + i * c = (1 + i) * b` is
`a = 1, b = 0, c = i`. -/
theorem irt_eq_iff_of_mem_example1Order {a b c : GaussianInt}
    (ha : a ∈ example1Order) (hb : b ∈ example1Order) (hc : c ∈ example1Order) :
    a + gaussianI * c = (1 + gaussianI) * b ↔
      (a = b ∧ b = c) ∨ (a = 1 ∧ b = 0 ∧ c = gaussianI) := by
  rw [example1Order_def] at ha hb hc
  rw [gaussianI_def] at ha hb hc ⊢
  suffices h : ∀ x ∈ ([1, 0, ⟨0, 1⟩] : List GaussianInt),
      ∀ y ∈ ([1, 0, ⟨0, 1⟩] : List GaussianInt),
      ∀ z ∈ ([1, 0, ⟨0, 1⟩] : List GaussianInt),
      (x + ⟨0, 1⟩ * z = (1 + ⟨0, 1⟩) * y ↔
        (x = y ∧ y = z) ∨ (x = 1 ∧ y = 0 ∧ z = ⟨0, 1⟩)) from h a ha b hb c hc
  decide

/-- The alphabet `{z | z ∈ example1Order} = {1, 0, i}` is IRT-carry-free in base `2 + 2i`. -/
theorem isIRTCarryFree_example1 :
    IsIRTCarryFree example1Base {z | z ∈ example1Order} := by
  rw [isIRTCarryFree_iff]
  refine ⟨by rw [isNontrivialGaussian_iff_one_lt_norm, norm_example1Base]; norm_num, ?_, ?_⟩
  · rw [isPartialResidueSystem_iff]
    intro a ha b hb hne
    apply not_dvd_of_norm_lt (sub_ne_zero.mpr hne)
    rw [Set.mem_ofPred_eq, example1Order_def, gaussianI_def] at ha hb
    rw [example1Base_def]
    suffices h : ∀ x ∈ ([1, 0, ⟨0, 1⟩] : List GaussianInt),
        ∀ y ∈ ([1, 0, ⟨0, 1⟩] : List GaussianInt),
        x ≠ y → (x - y).norm < (⟨2, 2⟩ : GaussianInt).norm from h a ha b hb hne
    decide
  · intro a ha b hb c hc hdvd
    by_contra hne
    refine not_dvd_of_norm_lt (sub_ne_zero.mpr hne) ?_ hdvd
    rw [Set.mem_ofPred_eq, example1Order_def, gaussianI_def] at ha hb hc
    rw [example1Base_def, gaussianI_def]
    suffices h : ∀ x ∈ ([1, 0, ⟨0, 1⟩] : List GaussianInt),
        ∀ y ∈ ([1, 0, ⟨0, 1⟩] : List GaussianInt),
        ∀ z ∈ ([1, 0, ⟨0, 1⟩] : List GaussianInt),
        (x + ⟨0, 1⟩ * z - (1 + ⟨0, 1⟩) * y).norm < (⟨2, 2⟩ : GaussianInt).norm from
      h a ha b hb c hc
    decide

/-- `example1Order = [1, 0, i]` is an IRT-peeling order. -/
theorem isIRTPeelingOrder_example1Order : IsIRTPeelingOrder example1Order := by
  rw [← isIRTPeelingOrderBool_eq_true_iff, example1Order_def, gaussianI_def]; decide

/-- The four IRT-peeling permutations of `{0, 1, i}`. -/
def example1PeelingOrders : List (List GaussianInt) :=
  [[1, 0, gaussianI], [gaussianI, 0, 1], [1, gaussianI, 0], [gaussianI, 1, 0]]

/-- Definitional unfolding of `example1PeelingOrders`. -/
theorem example1PeelingOrders_def :
    example1PeelingOrders =
      [[1, 0, gaussianI], [gaussianI, 0, 1], [1, gaussianI, 0], [gaussianI, 1, 0]] := by rfl

/-- There are `4` distinct orders in `example1PeelingOrders`. -/
theorem length_example1PeelingOrders : example1PeelingOrders.length = 4 := by
  rw [example1PeelingOrders_def]; rfl

/-- `example1PeelingOrders` is duplicate-free. -/
theorem nodup_example1PeelingOrders : example1PeelingOrders.Nodup := by
  rw [example1PeelingOrders_def, gaussianI_def]; decide

/-- `[0, 1, i]` is not an IRT-peeling order. -/
theorem not_isIRTPeelingOrder_zero_one_gaussianI :
    ¬ IsIRTPeelingOrder [0, 1, gaussianI] := by
  rw [← isIRTPeelingOrderBool_eq_true_iff, gaussianI_def]; decide

/-- `[0, i, 1]` is not an IRT-peeling order. -/
theorem not_isIRTPeelingOrder_zero_gaussianI_one :
    ¬ IsIRTPeelingOrder [0, gaussianI, 1] := by
  rw [← isIRTPeelingOrderBool_eq_true_iff, gaussianI_def]; decide

/-- Among all permutations of `[0, 1, i]`, `IsIRTPeelingOrder` holds for and only for the four
orders in `example1PeelingOrders`. -/
theorem isIRTPeelingOrder_perm_example1_iff {p : List GaussianInt}
    (hp : p.Perm [0, 1, gaussianI]) :
    IsIRTPeelingOrder p ↔ p ∈ example1PeelingOrders := by
  have hlen : p.length = 3 := hp.length_eq
  have hnd : p.Nodup := hp.nodup_iff.mpr (by rw [gaussianI_def]; decide)
  rcases p with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp at hlen
  have hx : x ∈ ([0, 1, ⟨0, 1⟩] : List GaussianInt) := by
    rw [← gaussianI_def]; exact hp.subset (by simp)
  have hy : y ∈ ([0, 1, ⟨0, 1⟩] : List GaussianInt) := by
    rw [← gaussianI_def]; exact hp.subset (by simp)
  have hz : z ∈ ([0, 1, ⟨0, 1⟩] : List GaussianInt) := by
    rw [← gaussianI_def]; exact hp.subset (by simp)
  rw [← isIRTPeelingOrderBool_eq_true_iff, example1PeelingOrders_def, gaussianI_def]
  suffices h : ∀ u ∈ ([0, 1, ⟨0, 1⟩] : List GaussianInt),
      ∀ v ∈ ([0, 1, ⟨0, 1⟩] : List GaussianInt),
      ∀ w ∈ ([0, 1, ⟨0, 1⟩] : List GaussianInt),
      [u, v, w].Nodup →
        (isIRTPeelingOrderBool [u, v, w] = true ↔
          [u, v, w] ∈ ([[1, 0, ⟨0, 1⟩], [⟨0, 1⟩, 0, 1], [1, ⟨0, 1⟩, 0], [⟨0, 1⟩, 1, 0]] :
            List (List GaussianInt))) from h x hx y hy z hz hnd
  decide

/-- Exponent simplification `log 3 / log (2 √2) = (2 log 3) / (3 log 2)`. -/
theorem example1_exponent_eq :
    Real.log 3 / Real.log (2 * Real.sqrt 2) = (2 * Real.log 3) / (3 * Real.log 2) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr h2pos
  have hlog2_ne : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one h2pos (by norm_num)
  have hden : Real.log (2 * Real.sqrt 2) = (3 / 2 : ℝ) * Real.log 2 := by
    rw [Real.log_mul (ne_of_gt h2pos) (ne_of_gt hsqrt_pos), Real.log_sqrt (le_of_lt h2pos)]; ring
  rw [hden]; field_simp [hlog2_ne]

/-- The three-digit construction exponent `(2 log 3) / (3 log 2)` exceeds `1`. -/
theorem one_lt_example1_exponent : 1 < (2 * Real.log 3) / (3 * Real.log 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ (by positivity)]
  have h89 : Real.log ((2 : ℝ) ^ 3) < Real.log ((3 : ℝ) ^ 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h89; push_cast at h89; linarith

end FirstExample

/-! ### Gaussian squares and the 8-point square-free forbidden configuration -/

section SquareFreeConfiguration

/-- Four Gaussian integers `(a, b, c, d)` form a nondegenerate square in cyclic order if there is a
nonzero step `w ∈ ℤ[i]` with `b = a + w`, `c = a + w + i * w`, and `d = a + i * w`. -/
def IsGaussianSquare (a b c d : GaussianInt) : Prop :=
  ∃ w : GaussianInt, w ≠ 0 ∧
    b = a + w ∧ c = a + w + gaussianI * w ∧ d = a + gaussianI * w

/-- Definitional unfolding of `IsGaussianSquare`. -/
theorem isGaussianSquare_def (a b c d : GaussianInt) :
    IsGaussianSquare a b c d =
      (∃ w : GaussianInt, w ≠ 0 ∧
        b = a + w ∧ c = a + w + gaussianI * w ∧ d = a + gaussianI * w) := by rfl

/-- Unfolding equivalence for `IsGaussianSquare`. -/
@[simp, grind =]
theorem isGaussianSquare_iff {a b c d : GaussianInt} :
    IsGaussianSquare a b c d ↔
      ∃ w : GaussianInt, w ≠ 0 ∧
        b = a + w ∧ c = a + w + gaussianI * w ∧ d = a + gaussianI * w := by rfl

/-- The four vertices of any `IsGaussianSquare` are pairwise distinct. -/
theorem pairwise_ne_of_isGaussianSquare {a b c d : GaussianInt}
    (h : IsGaussianSquare a b c d) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  rcases isGaussianSquare_iff.mp h with ⟨w, hw, rfl, rfl, rfl⟩
  have hi_ne : gaussianI ≠ 0 := by rw [gaussianI_def]; decide
  have h1m_ne : (-1 + gaussianI : GaussianInt) ≠ 0 := by rw [gaussianI_def]; decide
  refine ⟨fun heq ↦ hw (add_left_cancel (a := a) (by simpa using heq.symm)), ?_, ?_, ?_, ?_,
    fun heq ↦ hw (by linear_combination heq)⟩
  · intro heq; have h0 : (1 + gaussianI) * w = 0 := by linear_combination -heq
    exact hw ((mul_eq_zero.mp h0).resolve_left one_add_gaussianI_ne_zero)
  · intro heq; have h0 : gaussianI * w = 0 := by linear_combination -heq
    exact hw ((mul_eq_zero.mp h0).resolve_left hi_ne)
  · intro heq; have h0 : gaussianI * w = 0 := by linear_combination -heq
    exact hw ((mul_eq_zero.mp h0).resolve_left hi_ne)
  · intro heq; have h0 : (-1 + gaussianI) * w = 0 := by linear_combination -heq
    exact hw ((mul_eq_zero.mp h0).resolve_left h1m_ne)

private theorem not_isIRTPeelingOrder_of_closed_right_angles {p : List GaussianInt}
    {S : Set GaussianInt} (hne : S.Nonempty) (hsub : ∀ z ∈ S, z ∈ p)
    (hright : ∀ b ∈ S, ∃ a ∈ S, ∃ c ∈ S,
      a ≠ b ∧ a + gaussianI * c = (1 + gaussianI) * b) :
    ¬ IsIRTPeelingOrder p := by
  induction p with
  | nil => rcases hne with ⟨z, hz⟩; exact absurd (hsub z hz) List.not_mem_nil
  | cons x xs ih =>
    intro hp
    rcases isIRTPeelingOrder_cons_iff.mp hp with ⟨_, hhead, htail⟩
    by_cases hxS : x ∈ S
    · obtain ⟨a, haS, c, hcS, hne_ax, heq⟩ := hright x hxS
      exact hne_ax (hhead a (hsub a haS) c (hsub c hcS) heq).1
    · refine ih (fun z hz ↦ ?_) htail
      rcases List.mem_cons.mp (hsub z hz) with rfl | hmem
      · exact False.elim (hxS hz)
      · exact hmem

/-- No sequence `p` containing the four vertices of a nondegenerate square can satisfy
`IsIRTPeelingOrder`. -/
theorem not_isIRTPeelingOrder_of_square {p : List GaussianInt}
    {a b c d : GaussianInt} (ha : a ∈ p) (hb : b ∈ p) (hc : c ∈ p) (hd : d ∈ p)
    (hsq : IsGaussianSquare a b c d) : ¬ IsIRTPeelingOrder p := by
  have hpne := pairwise_ne_of_isGaussianSquare hsq
  rcases isGaussianSquare_iff.mp hsq with ⟨w, -, hbw, hcw, hdw⟩
  refine not_isIRTPeelingOrder_of_closed_right_angles
    (S := ({a, b, c, d} : Set GaussianInt)) ⟨a, by simp⟩ ?_ ?_
  · intro z hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
  · intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine ⟨b, by simp, d, by simp, hpne.1.symm, ?_⟩
      rw [hbw, hdw]; linear_combination w * gaussianI_sq
    · refine ⟨c, by simp, a, by simp, hpne.2.2.2.1.symm, ?_⟩
      rw [hbw, hcw]; ring
    · refine ⟨d, by simp, b, by simp, hpne.2.2.2.2.2.symm, ?_⟩
      rw [hbw, hcw, hdw]; linear_combination -w * gaussianI_sq
    · refine ⟨a, by simp, c, by simp, hpne.2.2.1, ?_⟩
      rw [hcw, hdw]; ring

/-- The 8-point square-free forbidden configuration on `{0, 1, 2} × {0, 1, 2, 3}`. -/
def squareFreeEight : List GaussianInt :=
  [⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 1⟩, ⟨0, 2⟩, ⟨2, 2⟩, ⟨0, 3⟩, ⟨1, 3⟩]

/-- Definitional unfolding of `squareFreeEight`. -/
theorem squareFreeEight_def :
    squareFreeEight =
      [⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 1⟩, ⟨0, 2⟩, ⟨2, 2⟩, ⟨0, 3⟩, ⟨1, 3⟩] := by rfl

/-- `squareFreeEight` has `8` points. -/
@[simp, grind =] theorem length_squareFreeEight : squareFreeEight.length = 8 := by
  rw [squareFreeEight_def]; rfl

/-- `squareFreeEight` has no duplicate points. -/
theorem nodup_squareFreeEight : squareFreeEight.Nodup := by rw [squareFreeEight_def]; decide

/-- `squareFreeEight` contains no four vertices of a nondegenerate Gaussian square. -/
theorem not_isGaussianSquare_of_mem_squareFreeEight {a b c d : GaussianInt}
    (ha : a ∈ squareFreeEight) (hb : b ∈ squareFreeEight)
    (hc : c ∈ squareFreeEight) (hd : d ∈ squareFreeEight) :
    ¬ IsGaussianSquare a b c d := by
  rintro hsq
  rcases isGaussianSquare_iff.mp hsq with ⟨w, hw, rfl, rfl, rfl⟩
  have hne : a + w ≠ a := fun h ↦ hw (add_left_cancel (a := a) (by simpa using h))
  have hc' : a + w + ⟨0, 1⟩ * (a + w - a) ∈
      ([⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 1⟩, ⟨0, 2⟩, ⟨2, 2⟩, ⟨0, 3⟩, ⟨1, 3⟩] : List GaussianInt) := by
    rw [← squareFreeEight_def, ← gaussianI_def, add_sub_cancel_left]; exact hc
  have hd' : a + ⟨0, 1⟩ * (a + w - a) ∈
      ([⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 1⟩, ⟨0, 2⟩, ⟨2, 2⟩, ⟨0, 3⟩, ⟨1, 3⟩] : List GaussianInt) := by
    rw [← squareFreeEight_def, ← gaussianI_def, add_sub_cancel_left]; exact hd
  rw [squareFreeEight_def] at ha hb
  suffices h : ∀ x ∈ ([⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 1⟩, ⟨0, 2⟩, ⟨2, 2⟩, ⟨0, 3⟩, ⟨1, 3⟩] :
        List GaussianInt),
      ∀ y ∈ ([⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 1⟩, ⟨0, 2⟩, ⟨2, 2⟩, ⟨0, 3⟩, ⟨1, 3⟩] : List GaussianInt),
      ¬ (y ≠ x ∧
        y + ⟨0, 1⟩ * (y - x) ∈
          ([⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 1⟩, ⟨0, 2⟩, ⟨2, 2⟩, ⟨0, 3⟩, ⟨1, 3⟩] : List GaussianInt) ∧
        x + ⟨0, 1⟩ * (y - x) ∈
          ([⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 1⟩, ⟨0, 2⟩, ⟨2, 2⟩, ⟨0, 3⟩, ⟨1, 3⟩] :
            List GaussianInt)) from
    h a ha (a + w) hb ⟨hne, hc', hd'⟩
  decide

/-- Every point of `squareFreeEight` is the right-angle vertex of a nondegenerate clockwise IRT
with all three vertices in `squareFreeEight`. -/
theorem exists_clockwiseIRT_of_mem_squareFreeEight {b : GaussianInt}
    (hb : b ∈ squareFreeEight) :
    ∃ a ∈ squareFreeEight, ∃ c ∈ squareFreeEight,
      a ≠ b ∧ a + gaussianI * c = (1 + gaussianI) * b := by
  rw [squareFreeEight_def] at hb ⊢; rw [gaussianI_def]; revert hb b; decide

/-- Every point of `squareFreeEight` is the right-angle vertex of a nondegenerate Euclidean
isosceles right triangle within `squareFreeEight`. -/
theorem exists_nondegenIRT_of_mem_squareFreeEight {b : GaussianInt}
    (hb : b ∈ squareFreeEight) :
    ∃ a ∈ squareFreeEight, ∃ c ∈ squareFreeEight,
      IsNondegenIRT (planePoint (toGridPoint a))
        (planePoint (toGridPoint b)) (planePoint (toGridPoint c)) := by
  obtain ⟨a, ha, c, hc, hne, heq⟩ := exists_clockwiseIRT_of_mem_squareFreeEight hb
  refine ⟨a, ha, c, hc, isNondegenIRT_iff.mpr ⟨Or.inl ?_, Or.inl ?_⟩⟩
  · exact fun hp ↦ hne (toGridPoint_injective (planePoint_injective hp))
  · exact isRightIsoscelesAt_planePoint_iff.mpr (Or.inl (isClockwiseIRT_iff_eq.mpr heq))

/-- No list containing all 8 points of `squareFreeEight` satisfies `IsIRTPeelingOrder`. -/
theorem not_isIRTPeelingOrder_of_subset_squareFreeEight {p : List GaussianInt}
    (hsub : ∀ z ∈ squareFreeEight, z ∈ p) : ¬ IsIRTPeelingOrder p :=
  not_isIRTPeelingOrder_of_closed_right_angles
    (S := {z | z ∈ squareFreeEight}) ⟨⟨0, 0⟩, by simp [squareFreeEight_def]⟩ hsub
    fun _ hb ↦ exists_clockwiseIRT_of_mem_squareFreeEight hb

/-- No permutation of `squareFreeEight` satisfies `IsIRTPeelingOrder`. -/
theorem not_isIRTPeelingOrder_of_perm_squareFreeEight {p : List GaussianInt}
    (hp : p.Perm squareFreeEight) : ¬ IsIRTPeelingOrder p :=
  not_isIRTPeelingOrder_of_subset_squareFreeEight fun _ hz ↦ hp.mem_iff.mpr hz

private def squareFreeSevenWitness (x : GaussianInt) : List GaussianInt :=
  if x = ⟨0, 0⟩ then [⟨2, 1⟩, ⟨1, 0⟩, ⟨2, 2⟩, ⟨0, 2⟩, ⟨1, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩]
  else if x = ⟨1, 0⟩ then [⟨0, 0⟩, ⟨2, 1⟩, ⟨0, 1⟩, ⟨2, 2⟩, ⟨0, 2⟩, ⟨1, 3⟩, ⟨0, 3⟩]
  else if x = ⟨0, 1⟩ then [⟨0, 0⟩, ⟨2, 1⟩, ⟨1, 0⟩, ⟨2, 2⟩, ⟨0, 2⟩, ⟨1, 3⟩, ⟨0, 3⟩]
  else if x = ⟨2, 1⟩ then [⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 2⟩, ⟨0, 2⟩, ⟨1, 3⟩, ⟨0, 3⟩]
  else if x = ⟨0, 2⟩ then [⟨0, 3⟩, ⟨2, 2⟩, ⟨1, 3⟩, ⟨2, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩]
  else if x = ⟨2, 2⟩ then [⟨1, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨2, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩]
  else if x = ⟨0, 3⟩ then [⟨2, 2⟩, ⟨1, 3⟩, ⟨2, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩]
  else [⟨0, 3⟩, ⟨2, 2⟩, ⟨0, 2⟩, ⟨2, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩]

/-- Removing any single point `x` from `squareFreeEight` yields a 7-point configuration that
admits a permutation satisfying `IsIRTPeelingOrder`. -/
theorem exists_perm_isIRTPeelingOrder_erase_squareFreeEight {x : GaussianInt}
    (hx : x ∈ squareFreeEight) :
    ∃ q : List GaussianInt, q.Perm (squareFreeEight.erase x) ∧ IsIRTPeelingOrder q := by
  refine ⟨squareFreeSevenWitness x, ?_, ?_⟩
  · rw [squareFreeEight_def] at hx ⊢; revert hx x; decide
  · rw [← isIRTPeelingOrderBool_eq_true_iff]; rw [squareFreeEight_def] at hx; revert hx x; decide

end SquareFreeConfiguration

/-! ### Staircase family and optimality at `k = 5` -/

section StaircaseScheme

/-- Base `β_k = (k + 1) + k i ∈ ℤ[i]` for the staircase construction family. -/
def staircaseBase (k : ℕ) : GaussianInt := ⟨(k : ℤ) + 1, (k : ℤ)⟩

/-- Definitional unfolding of `staircaseBase`. -/
theorem staircaseBase_def (k : ℕ) : staircaseBase k = ⟨(k : ℤ) + 1, (k : ℤ)⟩ := by rfl

/-- Real part of `staircaseBase k`. -/
@[simp, grind =] theorem staircaseBase_re (k : ℕ) : (staircaseBase k).re = (k : ℤ) + 1 := by rfl

/-- Imaginary part of `staircaseBase k`. -/
@[simp, grind =] theorem staircaseBase_im (k : ℕ) : (staircaseBase k).im = (k : ℤ) := by rfl

/-- Algebraic norm of `staircaseBase k` equals `2 k^2 + 2 k + 1`. -/
theorem norm_staircaseBase (k : ℕ) :
    (staircaseBase k).norm = 2 * (k : ℤ) ^ 2 + 2 * (k : ℤ) + 1 := by
  rw [staircaseBase_def, Zsqrtd.norm_def]; ring

/-- For every `k ≥ 1`, `staircaseBase k` is a nontrivial Gaussian integer. -/
theorem isNontrivialGaussian_staircaseBase {k : ℕ} (hk : 1 ≤ k) :
    IsNontrivialGaussian (staircaseBase k) := by
  rw [isNontrivialGaussian_iff_one_lt_norm, norm_staircaseBase]
  have hkZ : (1 : ℤ) ≤ k := by exact_mod_cast hk
  nlinarith

/-- The `m`-th point (`0 ≤ m < 2 * k`) of the staircase sequence in base `(k + 1) + k i`. -/
def staircasePoint (k : ℕ) (m : Fin (2 * k)) : GaussianInt :=
  if m.1 + 1 = 2 * k then ⟨(k : ℤ) + 1, (k : ℤ)⟩
  else if m.1 % 2 = 0 then ⟨((m.1 / 2 : ℕ) : ℤ) + 1, ((m.1 / 2 : ℕ) : ℤ) + 1⟩
  else ⟨((m.1 / 2 : ℕ) : ℤ) + 1, ((m.1 / 2 : ℕ) : ℤ) + 2⟩

/-- Definitional unfolding of `staircasePoint`. -/
theorem staircasePoint_def (k : ℕ) (m : Fin (2 * k)) :
    staircasePoint k m =
      if m.1 + 1 = 2 * k then ⟨(k : ℤ) + 1, (k : ℤ)⟩
      else if m.1 % 2 = 0 then ⟨((m.1 / 2 : ℕ) : ℤ) + 1, ((m.1 / 2 : ℕ) : ℤ) + 1⟩
      else ⟨((m.1 / 2 : ℕ) : ℤ) + 1, ((m.1 / 2 : ℕ) : ℤ) + 2⟩ := by rfl

/-- Staircase sequence `[(1, 1), (1, 2), (2, 2), (2, 3), ..., (k, k), (k + 1, k)]` of length
`2 * k`. -/
def staircaseOrder (k : ℕ) : List GaussianInt := List.ofFn (staircasePoint k)

/-- Definitional unfolding of `staircaseOrder`. -/
theorem staircaseOrder_def (k : ℕ) : staircaseOrder k = List.ofFn (staircasePoint k) := by rfl

/-- `staircaseOrder k` has length `2 * k`. -/
@[simp, grind =] theorem length_staircaseOrder (k : ℕ) : (staircaseOrder k).length = 2 * k := by
  rw [staircaseOrder_def, List.length_ofFn]

private lemma diagU_staircasePoint (k : ℕ) (m : Fin (2 * k)) :
    diagU (staircasePoint k m) = (m.1 : ℤ) + 2 := by
  rw [staircasePoint_def, diagU_def]; split_ifs <;> dsimp only <;> omega

private lemma diagV_staircasePoint_cases (k : ℕ) (m : Fin (2 * k)) :
    (m.1 + 1 = 2 * k ∧ diagV (staircasePoint k m) = 1) ∨
      (m.1 % 2 = 0 ∧ diagV (staircasePoint k m) = 0) ∨
      (m.1 % 2 = 1 ∧ m.1 + 1 < 2 * k ∧ diagV (staircasePoint k m) = -1) := by
  rw [staircasePoint_def, diagV_def]
  split_ifs with hlast heven
  · exact Or.inl ⟨hlast, by dsimp only; omega⟩
  · exact Or.inr (Or.inl ⟨heven, by dsimp only; omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega, by dsimp only; omega⟩)

private lemma mem_drop_ofFn_iff {α : Type*} {n : ℕ} (f : Fin n → α) (t : ℕ) (z : α) :
    z ∈ (List.ofFn f).drop t ↔ ∃ s : Fin n, t ≤ s.1 ∧ z = f s := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, hget⟩
    rw [List.length_drop, List.length_ofFn] at hi
    rw [List.getElem_drop, List.getElem_ofFn] at hget
    exact ⟨⟨t + i, by omega⟩, Nat.le_add_right t i, hget.symm⟩
  · rintro ⟨s, hts, rfl⟩
    refine ⟨s.1 - t, by rw [List.length_drop, List.length_ofFn]; omega, ?_⟩
    rw [List.getElem_drop, List.getElem_ofFn]; congr 1; ext; dsimp only; omega

/-- For every `k : ℕ`, `staircaseOrder k` is an IRT-peeling order. -/
theorem isIRTPeelingOrder_staircaseOrder (k : ℕ) : IsIRTPeelingOrder (staircaseOrder k) := by
  rw [isIRTPeelingOrder_iff]
  refine ⟨?_, ?_⟩
  · rw [staircaseOrder_def, List.nodup_ofFn]
    intro i j hij
    have hu : diagU (staircasePoint k i) = diagU (staircasePoint k j) := congrArg diagU hij
    rw [diagU_staircasePoint, diagU_staircasePoint] at hu; ext; omega
  · rintro ⟨t, ht⟩ a ha c hc heq
    have ht_lt : t < 2 * k := by simpa [length_staircaseOrder] using ht
    let t' : Fin (2 * k) := ⟨t, ht_lt⟩
    have ht'_val : t'.1 = t := rfl
    have hpt : (staircaseOrder k)[t] = staircasePoint k t' := by simp [staircaseOrder_def, t']
    change a ∈ peelingSuffix (staircaseOrder k) t at ha
    change c ∈ peelingSuffix (staircaseOrder k) t at hc
    rw [mem_peelingSuffix, staircaseOrder_def, mem_drop_ofFn_iff] at ha hc
    rcases ha with ⟨r, htr, rfl⟩; rcases hc with ⟨s, hts, rfl⟩
    change _ = (1 + gaussianI) * (staircaseOrder k)[t] at heq
    change staircasePoint k r = (staircaseOrder k)[t] ∧ staircasePoint k s = (staircaseOrder k)[t]
    rw [hpt] at heq ⊢
    have hUeq : diagU (staircasePoint k r) + diagV (staircasePoint k s) =
        diagU (staircasePoint k t') + diagV (staircasePoint k t') := by
      simpa [diagU_add, diagU_gaussianI_mul, diagU_one_add_gaussianI_mul] using congrArg diagU heq
    have hVeq : diagV (staircasePoint k r) - diagU (staircasePoint k s) =
        diagV (staircasePoint k t') - diagU (staircasePoint k t') := by
      simpa [diagV_add, diagV_gaussianI_mul, diagV_one_add_gaussianI_mul, sub_eq_add_neg]
        using congrArg diagV heq
    rw [diagU_staircasePoint, diagU_staircasePoint] at hUeq hVeq
    have hrV := diagV_staircasePoint_cases k r
    have hsV := diagV_staircasePoint_cases k s
    have htV := diagV_staircasePoint_cases k t'
    have hrt : r = t' := by
      ext
      rcases htV with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩ | ⟨ht1, ht2, ht3⟩ <;>
        rcases hrV with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ <;>
        rcases hsV with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ | ⟨hs1, hs2, hs3⟩ <;> omega
    have hst : s = t' := by
      ext
      rcases htV with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩ | ⟨ht1, ht2, ht3⟩ <;>
        rcases hrV with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ <;>
        rcases hsV with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ | ⟨hs1, hs2, hs3⟩ <;> omega
    exact ⟨congrArg (staircasePoint k) hrt, congrArg (staircasePoint k) hst⟩

private def stairL1 (k : ℕ) (z : GaussianInt) : ℤ := ((k : ℤ) + 1) * z.re + (k : ℤ) * z.im
private def stairL2 (k : ℕ) (z : GaussianInt) : ℤ := ((k : ℤ) + 1) * z.im - (k : ℤ) * z.re

private lemma stairL_sub_of_dvd {k : ℕ} {a b q : GaussianInt} (hq : a - b = staircaseBase k * q) :
    (staircaseBase k).norm * q.re = stairL1 k a - stairL1 k b ∧
      (staircaseBase k).norm * q.im = stairL2 k a - stairL2 k b := by
  have h1 : stairL1 k (staircaseBase k * q) = (staircaseBase k).norm * q.re := by
    simp only [stairL1, staircaseBase_def, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.norm_def]; ring
  have h2 : stairL2 k (staircaseBase k * q) = (staircaseBase k).norm * q.im := by
    simp only [stairL2, staircaseBase_def, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.norm_def]; ring
  rw [← h1, ← h2, ← hq]
  simp only [stairL1, stairL2, Zsqrtd.re_sub, Zsqrtd.im_sub]
  exact ⟨by ring, by ring⟩

private lemma stairL_carry_of_dvd {k : ℕ} {a b c q : GaussianInt}
    (hq : a + gaussianI * c - (1 + gaussianI) * b = staircaseBase k * q) :
    (staircaseBase k).norm * q.re = stairL1 k a - stairL2 k c - (stairL1 k b - stairL2 k b) ∧
      (staircaseBase k).norm * q.im = stairL2 k a + stairL1 k c - (stairL1 k b + stairL2 k b) := by
  have h1 : stairL1 k (staircaseBase k * q) = (staircaseBase k).norm * q.re := by
    simp only [stairL1, staircaseBase_def, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.norm_def]; ring
  have h2 : stairL2 k (staircaseBase k * q) = (staircaseBase k).norm * q.im := by
    simp only [stairL2, staircaseBase_def, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.norm_def]; ring
  rw [← h1, ← h2, ← hq, gaussianI_def]
  simp only [stairL1, stairL2, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_add, Zsqrtd.im_add,
    Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_one, Zsqrtd.im_one]
  exact ⟨by ring, by ring⟩

private lemma stairL_bounds_of_staircasePoint {k : ℕ} (hk : 1 ≤ k) (m : Fin (2 * k)) :
    2 * (k : ℤ) + 1 ≤ stairL1 k (staircasePoint k m) ∧
      stairL1 k (staircasePoint k m) ≤ (staircaseBase k).norm ∧
      0 ≤ stairL2 k (staircasePoint k m) ∧
      stairL2 k (staircasePoint k m) ≤ 2 * (k : ℤ) ∧
      2 * (k : ℤ) + 2 ≤ stairL1 k (staircasePoint k m) + stairL2 k (staircasePoint k m) ∧
      stairL1 k (staircasePoint k m) + stairL2 k (staircasePoint k m) ≤ (staircaseBase k).norm ∧
      2 * (k : ℤ) - 1 ≤ stairL1 k (staircasePoint k m) - stairL2 k (staircasePoint k m) := by
  rw [norm_staircaseBase, staircasePoint_def]
  have hkZ : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hj0 : (0 : ℤ) ≤ ((m.1 / 2 : ℕ) : ℤ) := Int.natCast_nonneg _
  split_ifs with hlast heven
  · dsimp only [stairL1, stairL2]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith,
      by nlinarith, by nlinarith, by nlinarith⟩
  · have hjk : ((m.1 / 2 : ℕ) : ℤ) + 1 ≤ k := by exact_mod_cast (show m.1 / 2 + 1 ≤ k by omega)
    dsimp only [stairL1, stairL2]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith,
      by nlinarith, by nlinarith, by nlinarith⟩
  · have hjk : ((m.1 / 2 : ℕ) : ℤ) + 2 ≤ k := by exact_mod_cast (show m.1 / 2 + 2 ≤ k by omega)
    dsimp only [stairL1, stairL2]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith,
      by nlinarith, by nlinarith, by nlinarith⟩

/-- For every `k ≥ 1`, `{z | z ∈ staircaseOrder k}` is an IRT-carry-free alphabet in base
`staircaseBase k = (k + 1) + k i`. -/
theorem isIRTCarryFree_staircase {k : ℕ} (hk : 1 ≤ k) :
    IsIRTCarryFree (staircaseBase k) {z | z ∈ staircaseOrder k} := by
  have hkZ : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hN_gt : 2 * (k : ℤ) < (staircaseBase k).norm := by rw [norm_staircaseBase]; nlinarith
  rw [isIRTCarryFree_iff]
  refine ⟨isNontrivialGaussian_staircaseBase hk, ?_, ?_⟩
  · rw [isPartialResidueSystem_iff]
    intro a ha b hb hne ⟨q, hq⟩
    rw [Set.mem_ofPred_eq, staircaseOrder_def, List.mem_ofFn] at ha hb
    rcases ha with ⟨ma, rfl⟩; rcases hb with ⟨mb, rfl⟩
    have hba := stairL_bounds_of_staircasePoint hk ma
    have hbb := stairL_bounds_of_staircasePoint hk mb
    obtain ⟨h1, h2⟩ := stairL_sub_of_dvd hq
    have hq0 : q = 0 := by ext <;> simp [show q.re = 0 by nlinarith, show q.im = 0 by nlinarith]
    rw [hq0, mul_zero] at hq; exact hne (sub_eq_zero.mp hq)
  · intro a ha b hb c hc ⟨q, hq⟩
    rw [Set.mem_ofPred_eq, staircaseOrder_def, List.mem_ofFn] at ha hb hc
    rcases ha with ⟨ma, rfl⟩; rcases hb with ⟨mb, rfl⟩; rcases hc with ⟨mc, rfl⟩
    have hba := stairL_bounds_of_staircasePoint hk ma
    have hbb := stairL_bounds_of_staircasePoint hk mb
    have hbc := stairL_bounds_of_staircasePoint hk mc
    obtain ⟨h1, h2⟩ := stairL_carry_of_dvd hq
    have hq0 : q = 0 := by ext <;> simp [show q.re = 0 by nlinarith, show q.im = 0 by nlinarith]
    rw [hq0, mul_zero] at hq; exact sub_eq_zero.mp hq

/-- Base `β = 6 + 5i` (`staircaseBase 5`) for the 10-digit staircase construction. -/
def example2Base : GaussianInt := staircaseBase 5

/-- Definitional unfolding of `example2Base`. -/
theorem example2Base_def : example2Base = staircaseBase 5 := by rfl

/-- Explicit coordinates `example2Base = 6 + 5i`. -/
theorem example2Base_eq : example2Base = ⟨6, 5⟩ := by
  rw [example2Base_def, staircaseBase_def]; norm_num

/-- Algebraic norm of `example2Base` is `61`. -/
theorem norm_example2Base : example2Base.norm = 61 := by
  rw [example2Base_def, norm_staircaseBase]; norm_num

/-- The 10-element staircase sequence `staircaseOrder 5` in base `6 + 5i`. -/
def example2Order : List GaussianInt := staircaseOrder 5

/-- Definitional unfolding of `example2Order`. -/
theorem example2Order_def : example2Order = staircaseOrder 5 := by rfl

/-- Explicit 10-point listing of `example2Order`. -/
theorem example2Order_eq :
    example2Order =
      [⟨1, 1⟩, ⟨1, 2⟩, ⟨2, 2⟩, ⟨2, 3⟩, ⟨3, 3⟩, ⟨3, 4⟩, ⟨4, 4⟩, ⟨4, 5⟩, ⟨5, 5⟩, ⟨6, 5⟩] := by
  simp only [example2Order_def, staircaseOrder_def, List.ofFn_succ, List.ofFn_zero,
    staircasePoint_def]
  decide

/-- `example2Order` has length `10`. -/
@[simp, grind =] theorem length_example2Order : example2Order.length = 10 := by
  rw [example2Order_def, length_staircaseOrder]

/-- `{z | z ∈ example2Order}` is IRT-carry-free in base `example2Base = 6 + 5i`. -/
theorem isIRTCarryFree_example2 :
    IsIRTCarryFree example2Base {z | z ∈ example2Order} := by
  rw [example2Base_def, example2Order_def]; exact isIRTCarryFree_staircase (by decide)

/-- `example2Order` is an IRT-peeling order. -/
theorem isIRTPeelingOrder_example2Order : IsIRTPeelingOrder example2Order := by
  rw [example2Order_def]; exact isIRTPeelingOrder_staircaseOrder 5

/-- Exponent simplification `log 10 / log (√61) = log 100 / log 61` for `k = 5`. -/
theorem example2_exponent_eq :
    Real.log 10 / Real.log (Real.sqrt 61) = Real.log 100 / Real.log 61 := by
  have h61_pos : (0 : ℝ) < 61 := by norm_num
  have hlog61_ne : Real.log 61 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one h61_pos (by norm_num)
  have h100 : (100 : ℝ) = (10 : ℝ) ^ 2 := by norm_num
  rw [Real.log_sqrt (le_of_lt h61_pos), h100, Real.log_pow]
  push_cast; field_simp [hlog61_ne]

private lemma staircase_pow_lt {k : ℕ} (hk : 1 ≤ k) (hne : k ≠ 5) :
    (4 * k ^ 2) ^ 25 < (2 * k ^ 2 + 2 * k + 1) ^ 28 := by
  by_cases hk13 : k < 13
  · interval_cases k <;> first | exact absurd rfl hne | norm_num
  · push Not at hk13
    have h13 : 2 ^ 22 < k ^ 6 :=
      lt_of_lt_of_le (by norm_num : 2 ^ 22 < 13 ^ 6) (Nat.pow_le_pow_left hk13 6)
    have hk50 : 0 < k ^ 50 := Nat.pos_of_ne_zero (pow_ne_zero 50 (by omega))
    have hstep1 : (4 * k ^ 2) ^ 25 < (2 * k ^ 2) ^ 28 := by
      calc (4 * k ^ 2) ^ 25 = 2 ^ 28 * (2 ^ 22 * k ^ 50) := by ring
        _ < 2 ^ 28 * (k ^ 6 * k ^ 50) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h13 hk50) (by positivity)
        _ = (2 * k ^ 2) ^ 28 := by ring
    exact lt_of_lt_of_le hstep1 (Nat.pow_le_pow_left (by omega) 28)

/-- For every positive integer `k ≠ 5`, the staircase exponent `log (4 k^2) / log (2 k^2 + 2 k + 1)`
is strictly smaller than `log 100 / log 61`. -/
theorem staircase_exponent_lt_max {k : ℕ} (hk : 1 ≤ k) (hne : k ≠ 5) :
    Real.log (4 * (k : ℝ) ^ 2) / Real.log (2 * (k : ℝ) ^ 2 + 2 * k + 1) <
      Real.log 100 / Real.log 61 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnum_pos : (0 : ℝ) < 4 * (k : ℝ) ^ 2 := by nlinarith
  have hlog_den_pos : 0 < Real.log (2 * (k : ℝ) ^ 2 + 2 * k + 1) := Real.log_pos (by nlinarith)
  have hlog61_pos : 0 < Real.log 61 := Real.log_pos (by norm_num)
  have hpowR : (4 * (k : ℝ) ^ 2) ^ 25 < (2 * (k : ℝ) ^ 2 + 2 * k + 1) ^ 28 := by
    exact_mod_cast staircase_pow_lt hk hne
  have hlog1 :
      25 * Real.log (4 * (k : ℝ) ^ 2) < 28 * Real.log (2 * (k : ℝ) ^ 2 + 2 * k + 1) := by
    simpa [Real.log_pow] using Real.log_lt_log (pow_pos hnum_pos 25) hpowR
  have hlt_mid :
      Real.log (4 * (k : ℝ) ^ 2) / Real.log (2 * (k : ℝ) ^ 2 + 2 * k + 1) < 28 / 25 := by
    rw [div_lt_div_iff₀ hlog_den_pos (by norm_num : (0 : ℝ) < 25)]; linarith
  have h61_lt : (61 : ℝ) ^ 28 < 100 ^ 25 := by norm_num
  have hlog2 : 28 * Real.log 61 < 25 * Real.log 100 := by
    simpa [Real.log_pow] using Real.log_lt_log (by positivity) h61_lt
  have hmid_lt : (28 / 25 : ℝ) < Real.log 100 / Real.log 61 := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 25) hlog61_pos]; linarith
  exact lt_trans hlt_mid hmid_lt

/-- Among all staircase constructions with integer parameter `k ≥ 1`, the exponent
`log (4 k^2) / log (2 k^2 + 2 k + 1)` never exceeds `log 100 / log 61`. -/
theorem staircase_exponent_le_max {k : ℕ} (hk : 1 ≤ k) :
    Real.log (4 * (k : ℝ) ^ 2) / Real.log (2 * (k : ℝ) ^ 2 + 2 * k + 1) ≤
      Real.log 100 / Real.log 61 := by
  by_cases h5 : k = 5
  · subst h5; norm_num
  · exact le_of_lt (staircase_exponent_lt_max hk h5)

/-- For `k ≥ 1`, the staircase exponent `log (4 k^2) / log (2 k^2 + 2 k + 1)` equals
`log 100 / log 61` if and only if `k = 5`. -/
theorem staircase_exponent_eq_max_iff {k : ℕ} (hk : 1 ≤ k) :
    Real.log (4 * (k : ℝ) ^ 2) / Real.log (2 * (k : ℝ) ^ 2 + 2 * k + 1) =
      Real.log 100 / Real.log 61 ↔ k = 5 :=
  ⟨fun heq ↦ by by_contra hne; exact ne_of_lt (staircase_exponent_lt_max hk hne) heq,
   by rintro rfl; norm_num⟩

end StaircaseScheme

end Papers.arxiv_2607_22828
