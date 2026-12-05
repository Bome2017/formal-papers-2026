module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Finkel, Jérôme Leroux, "Extending the
   Ginsburg-Spanier Theorem to Functions and Mixed Arithmetic", arXiv:2607.05701,
   https://arxiv.org/abs/2607.05701. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05701.Defs
public import Papers.arxiv_2607_05701.Polyhedra
public import Papers.arxiv_2607_05701.RealTheory
public import Papers.arxiv_2607_05701.IntegerTheory
public import Papers.arxiv_2607_05701.MixedLang
public import Papers.arxiv_2607_05701.MixedSets

import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Finiteness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mixed Definable Functions Are Piecewise-Simple (Section 5.5)

This module formalizes Section 5.5 of Finkel and Leroux,
*Extending the Ginsburg--Spanier Theorem to Functions and Mixed Arithmetic* (`arXiv:2607.05701`),
together with non-degenerate concrete witnesses for the main characterizations.

## Main results

- `IsSimple.isMixedLinear` and `isSimple_iff_isMixedLinear_of_isSemiPolinear`
  (Remark `rem:simple`, `main.tex:685-694`): every simple function is mixed-linear, and on a
  semi-polinear domain the two notions coincide.
- `floor_isSimpleScalar`, `fract_isSimpleScalar`, `floor_not_isPiecewiseLinear`, and
  `fract_not_isPiecewiseLinear` (Remark `rem:simple`, `main.tex:689-690`): the integer-part and
  fractional-part functions are simple but not `FO(ℝ, +, ≤)`-piecewise `ℚ`-linear.
- `thm_mixed_functions` (Theorem `thm:mixed-functions`, `main.tex:696-791`): a partial function
  `f : ℝ^n →. ℝ^q` is definable in `FO(ℝ, ℤ, +, ≤)` if and only if it is piecewise-simple.
- `thm_mixed_pw` (Corollary `thm:mixed-pw`, `main.tex:793-802`): a partial function
  `f : ℝ^n →. ℝ^q` is definable in `FO(ℝ, ℤ, +, ≤)` if and only if it is
  `FO(ℝ, ℤ, +, ≤)`-piecewise mixed-linear.
-/

public section

namespace Papers.arxiv_2607_05701

open FirstOrder FirstOrder.Language Matrix Set

/-! ### Remark `rem:simple`: Simple Functions, Mixed-Linearity, Floor, and Fractional Part -/

/-- **Remark `rem:simple` (`main.tex:691-692`).**
Every simple partial function `f : ℝ^n →. ℝ^q` is mixed-linear (`N = B - A`). -/
theorem IsSimple.isMixedLinear {n q : ℕ} {f : (Fin n → ℝ) →. (Fin q → ℝ)} (hf : IsSimple f) :
    IsMixedLinear f := by
  rw [isSimple_iff] at hf
  rw [isMixedLinear_iff]
  rcases hf with ⟨_, α, A, B, hAB⟩
  refine ⟨A, B - A, α, fun a ha ↦ ?_⟩
  have hmem := hAB (vecFract a) (vecFloor a) (vecFract_mem_unitCube a)
    (by rwa [vecFract_add_vecFloor])
  rw [vecFract_add_vecFloor] at hmem
  convert hmem using 1
  ext j
  have ha_eq : ∀ i : Fin n, a i = vecFract a i + (vecFloor a i : ℝ) := fun i ↦ by
    have := (congr_fun (vecFract_add_vecFloor a) i).symm
    simpa only [Pi.add_apply, intVecToReal_apply] using this
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, ratMatToReal_apply, ratVecToReal_apply,
    Matrix.sub_apply, Rat.cast_sub, intVecToReal_apply, ha_eq]
  have hsub :
      ∑ i : Fin n, ((B j i : ℝ) - (A j i : ℝ)) * (vecFloor a i : ℝ) =
      (∑ i : Fin n, (B j i : ℝ) * (vecFloor a i : ℝ)) -
      (∑ i : Fin n, (A j i : ℝ) * (vecFloor a i : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hadd :
      ∑ i : Fin n, (A j i : ℝ) * (vecFract a i + (vecFloor a i : ℝ)) =
      (∑ i : Fin n, (A j i : ℝ) * vecFract a i) +
      (∑ i : Fin n, (A j i : ℝ) * (vecFloor a i : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsub, hadd]
  ring

/-- On a semi-polinear domain, a partial function `f : ℝ^n →. ℝ^q` is simple if and only if it
is mixed-linear. -/
theorem isSimple_iff_isMixedLinear_of_isSemiPolinear {n q : ℕ} {f : (Fin n → ℝ) →. (Fin q → ℝ)}
    (hdom : IsSemiPolinear f.Dom) : IsSimple f ↔ IsMixedLinear f := by
  constructor
  · exact IsSimple.isMixedLinear
  · intro hf
    rw [isMixedLinear_iff] at hf
    rw [isSimple_iff]
    rcases hf with ⟨M, N, v, hMN⟩
    refine ⟨hdom, v, M, M + N, fun c z hc hcz ↦ ?_⟩
    have hmem := hMN (c + intVecToReal z) hcz
    have hfl : vecFloor (c + intVecToReal z) = z := (unique_fract_floor_decomp hc (z := z)).2
    rw [hfl] at hmem
    convert hmem using 1
    ext j
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, ratMatToReal_apply, ratVecToReal_apply,
      Matrix.add_apply, Rat.cast_add, intVecToReal_apply]
    have h1 :
        ∑ i : Fin n, (M j i : ℝ) * (c i + (z i : ℝ)) =
        (∑ i : Fin n, (M j i : ℝ) * c i) + (∑ i : Fin n, (M j i : ℝ) * (z i : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have h2 :
        ∑ i : Fin n, ((M j i : ℝ) + (N j i : ℝ)) * (z i : ℝ) =
        (∑ i : Fin n, (M j i : ℝ) * (z i : ℝ)) + (∑ i : Fin n, (N j i : ℝ) * (z i : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h1, h2]
    ring

/-- The integer-part (floor) function `[·] : ℝ^1 →. ℝ` as a total partial function. -/
noncomputable def floorPFun : (Fin 1 → ℝ) →. ℝ :=
  PFun.lift fun x : Fin 1 → ℝ ↦ (⌊x 0⌋ : ℝ)

/-- The fractional-part function `{·} : ℝ^1 →. ℝ` as a total partial function. -/
noncomputable def fractPFun : (Fin 1 → ℝ) →. ℝ :=
  PFun.lift fun x : Fin 1 → ℝ ↦ Int.fract (x 0)

/-- **Remark `rem:simple` (`main.tex:689`).**
The integer-part function `⌊·⌋` is simple (with `α = 0`, `a = 0`, `b = 1`). -/
theorem floor_isSimpleScalar : IsSimpleScalar floorPFun := by
  rw [isSimpleScalar_iff]
  refine ⟨by simpa [floorPFun] using IsSemiPolinear.univ 1, 0, fun _ ↦ 0, fun _ ↦ 1,
    fun c z hc _ ↦ ?_⟩
  simp only [floorPFun, PFun.lift, Part.mem_some_iff, Rat.cast_zero, zero_add, Fin.sum_univ_one,
    zero_mul, Rat.cast_one, one_mul, Pi.add_apply, intVecToReal_apply]
  have hfl : ⌊c 0 + (z 0 : ℝ)⌋ = z 0 := by
    have := congr_fun (unique_fract_floor_decomp hc (z := z)).2 0
    simpa [vecFloor_apply, intVecToReal_apply] using this
  rw [hfl]

/-- **Remark `rem:simple` (`main.tex:690`).**
The fractional-part function `{·}` is simple (with `α = 0`, `a = 1`, `b = 0`). -/
theorem fract_isSimpleScalar : IsSimpleScalar fractPFun := by
  rw [isSimpleScalar_iff]
  refine ⟨by simpa [fractPFun] using IsSemiPolinear.univ 1, 0, fun _ ↦ 1, fun _ ↦ 0,
    fun c z hc _ ↦ ?_⟩
  simp only [fractPFun, PFun.lift, Part.mem_some_iff, Rat.cast_zero, zero_add, Fin.sum_univ_one,
    Rat.cast_one, one_mul, zero_mul, add_zero, Pi.add_apply, intVecToReal_apply]
  have hfr : Int.fract (c 0 + (z 0 : ℝ)) = c 0 := by
    have := congr_fun (unique_fract_floor_decomp hc (z := z)).1 0
    simpa [vecFract_apply, intVecToReal_apply] using this
  rw [hfr]

/-- Every nonempty open real interval `(a, b)` is infinite. -/
private theorem real_Ioo_infinite {a b : ℝ} (hab : a < b) : (Set.Ioo a b).Infinite := by
  let g : ℕ → ℝ := fun k ↦ a + (b - a) / ((k : ℝ) + 2)
  have hg_inj : Function.Injective g := by
    intro k₁ k₂ h
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hdiv : (b - a) / ((k₁ : ℝ) + 2) = (b - a) / ((k₂ : ℝ) + 2) := by
      dsimp only [g] at h; linarith
    have hk1 : (k₁ : ℝ) + 2 ≠ 0 := by positivity
    have hk2 : (k₂ : ℝ) + 2 ≠ 0 := by positivity
    have hmul : (b - a) * ((k₂ : ℝ) + 2) = (b - a) * ((k₁ : ℝ) + 2) := by
      rwa [div_eq_div_iff hk1 hk2] at hdiv
    have hkeq : (k₁ : ℝ) = (k₂ : ℝ) := by nlinarith
    exact Nat.cast_injective hkeq
  have hg_mem : ∀ k : ℕ, g k ∈ Set.Ioo a b := by
    intro k
    have hba : 0 < b - a := sub_pos.mpr hab
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk_gt1 : (1 : ℝ) < (k : ℝ) + 2 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    refine ⟨?_, ?_⟩
    · dsimp only [g]
      have : 0 < (b - a) / ((k : ℝ) + 2) := div_pos hba hk_pos
      linarith
    · dsimp only [g]
      have : (b - a) / ((k : ℝ) + 2) < b - a := (div_lt_iff₀ hk_pos).mpr (by nlinarith)
      linarith
  exact Set.infinite_of_injective_forall_mem hg_inj hg_mem

/-- **Remark `rem:simple` (`main.tex:690`).**
The integer-part function `⌊·⌋` is NOT `FO(ℝ, +, ≤)`-piecewise `ℚ`-linear. -/
theorem floor_not_isPiecewiseLinear :
    ¬ IsPiecewiseLinear addOrderLang (floorPFun.map fun y (_ : Fin 1) ↦ y) := by
  classical
  rw [isPiecewiseLinear_iff]
  rintro ⟨P, hP, hlin⟩
  have hP_fp := isFinitePartition_iff.mp hP.isFinitePartition
  have hdom_univ : (floorPFun.map fun y (_ : Fin 1) ↦ y).Dom = Set.univ := by
    ext x; simp [floorPFun]
  let : Fintype P := hP_fp.1.fintype
  have hcoeff : ∀ X : P, ∃ (m v : ℚ), ∀ x ∈ X.1, (m : ℝ) * x 0 + (v : ℝ) = (⌊x 0⌋ : ℝ) := by
    intro X
    have hl := (isQLinear_restrict_iff (hP.subset_of_mem X.2)).mp (hlin X.1 X.2)
    rcases hl with ⟨M, v, hMv⟩
    refine ⟨M 0 0, v 0, fun x hx ↦ ?_⟩
    have hmem := hMv x hx
    simp only [floorPFun, PFun.mem_map, PFun.lift, Part.mem_some_iff] at hmem
    rcases hmem with ⟨y, rfl, hy⟩
    have hy0 := congr_fun hy 0
    simpa [Matrix.mulVec, dotProduct, ratMatToReal_apply, ratVecToReal_apply] using hy0.symm
  choose m v hmv using hcoeff
  -- Choose `K : ℕ` strictly larger than all intercepts `v X` (so no `m X = 0` meets `(K, K + 1)`).
  let K : ℕ := (Finset.univ.sup fun X : P ↦ ⌈(v X : ℝ)⌉₊) + 1
  have hK_gt : ∀ X : P, (v X : ℝ) < (K : ℝ) := by
    intro X
    have hle : ⌈(v X : ℝ)⌉₊ ≤ Finset.univ.sup (fun Y : P ↦ ⌈(v Y : ℝ)⌉₊) :=
      Finset.le_sup (f := fun Y : P ↦ ⌈(v Y : ℝ)⌉₊) (Finset.mem_univ X)
    have hlt : (⌈(v X : ℝ)⌉₊ : ℝ) < (K : ℝ) := by
      have : ⌈(v X : ℝ)⌉₊ < K := Nat.lt_succ_of_le hle
      exact_mod_cast this
    exact lt_of_le_of_lt (Nat.le_ceil _) hlt
  have hIoo_sub : Set.Ioo (K : ℝ) ((K : ℝ) + 1) ⊆
      ⋃ X : P, { t : ℝ | (m X : ℝ) * t + (v X : ℝ) = (K : ℝ) } := by
    intro t ht
    have hx_dom : (fun _ : Fin 1 ↦ t) ∈ ⋃₀ P := by
      rw [hP_fp.2.2.2, hdom_univ]; trivial
    rcases Set.mem_sUnion.mp hx_dom with ⟨X, hXP, hxX⟩
    refine Set.mem_iUnion.mpr ⟨⟨X, hXP⟩, ?_⟩
    have heq := hmv ⟨X, hXP⟩ (fun _ ↦ t) hxX
    have hfl : ⌊t⌋ = (K : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨le_of_lt ht.1, by push_cast; exact ht.2⟩
    simpa [hfl] using heq
  have hfin_piece : ∀ X : P, ({ t : ℝ | (m X : ℝ) * t + (v X : ℝ) = (K : ℝ) }).Finite := by
    intro X
    by_cases hm0 : m X = 0
    · have hemp : { t : ℝ | (m X : ℝ) * t + (v X : ℝ) = (K : ℝ) } = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, hm0, Rat.cast_zero, zero_mul, zero_add,
          Set.mem_empty_iff_false, iff_false]
        exact ne_of_lt (hK_gt X)
      rw [hemp]; exact Set.finite_empty
    · have hmR : (m X : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hm0
      have hss : ({ t : ℝ | (m X : ℝ) * t + (v X : ℝ) = (K : ℝ) }).Subsingleton := by
        intro t₁ ht₁ t₂ ht₂
        have : (m X : ℝ) * (t₁ - t₂) = 0 := by
          simp only [Set.mem_ofPred_eq] at ht₁ ht₂
          linarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hmR
        · linarith
      exact hss.finite
  have hIoo_fin : (Set.Ioo (K : ℝ) ((K : ℝ) + 1)).Finite :=
    (Set.finite_iUnion hfin_piece).subset hIoo_sub
  exact (real_Ioo_infinite (by linarith : (K : ℝ) < (K : ℝ) + 1)) hIoo_fin

/-- **Remark `rem:simple` (`main.tex:690`).**
The fractional-part function `{·}` is NOT `FO(ℝ, +, ≤)`-piecewise `ℚ`-linear. -/
theorem fract_not_isPiecewiseLinear :
    ¬ IsPiecewiseLinear addOrderLang (fractPFun.map fun y (_ : Fin 1) ↦ y) := by
  classical
  rw [isPiecewiseLinear_iff]
  rintro ⟨P, hP, hlin⟩
  have hP_fp := isFinitePartition_iff.mp hP.isFinitePartition
  have hdom_univ : (fractPFun.map fun y (_ : Fin 1) ↦ y).Dom = Set.univ := by
    ext x; simp [fractPFun]
  let : Fintype P := hP_fp.1.fintype
  have hcoeff : ∀ X : P, ∃ (m v : ℚ), ∀ x ∈ X.1, (m : ℝ) * x 0 + (v : ℝ) = Int.fract (x 0) := by
    intro X
    have hl := (isQLinear_restrict_iff (hP.subset_of_mem X.2)).mp (hlin X.1 X.2)
    rcases hl with ⟨M, v, hMv⟩
    refine ⟨M 0 0, v 0, fun x hx ↦ ?_⟩
    have hmem := hMv x hx
    simp only [fractPFun, PFun.mem_map, PFun.lift, Part.mem_some_iff] at hmem
    rcases hmem with ⟨y, rfl, hy⟩
    have hy0 := congr_fun hy 0
    simpa [Matrix.mulVec, dotProduct, ratMatToReal_apply, ratVecToReal_apply] using hy0.symm
  choose m v hmv using hcoeff
  let K : ℕ := (Finset.univ.sup fun X : P ↦ ⌈-(v X : ℝ)⌉₊) + 1
  have hK_gt : ∀ X : P, -(v X : ℝ) < (K : ℝ) := by
    intro X
    have hle : ⌈-(v X : ℝ)⌉₊ ≤ Finset.univ.sup (fun Y : P ↦ ⌈-(v Y : ℝ)⌉₊) :=
      Finset.le_sup (f := fun Y : P ↦ ⌈-(v Y : ℝ)⌉₊) (Finset.mem_univ X)
    have hlt : (⌈-(v X : ℝ)⌉₊ : ℝ) < (K : ℝ) := by
      have : ⌈-(v X : ℝ)⌉₊ < K := Nat.lt_succ_of_le hle
      exact_mod_cast this
    exact lt_of_le_of_lt (Nat.le_ceil _) hlt
  have hIoo_sub : Set.Ioo (K : ℝ) ((K : ℝ) + 1) ⊆
      ⋃ X : P, { t : ℝ | ((1 : ℝ) - (m X : ℝ)) * t = (K : ℝ) + (v X : ℝ) } := by
    intro t ht
    have hx_dom : (fun _ : Fin 1 ↦ t) ∈ ⋃₀ P := by
      rw [hP_fp.2.2.2, hdom_univ]; trivial
    rcases Set.mem_sUnion.mp hx_dom with ⟨X, hXP, hxX⟩
    refine Set.mem_iUnion.mpr ⟨⟨X, hXP⟩, ?_⟩
    have heq := hmv ⟨X, hXP⟩ (fun _ ↦ t) hxX
    have hfl : ⌊t⌋ = (K : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨le_of_lt ht.1, by push_cast; exact ht.2⟩
    have hfr : Int.fract t = t - (K : ℝ) := by
      rw [Int.fract, hfl]; simp
    simp only [Set.mem_ofPred_eq]
    rw [hfr] at heq
    linarith
  have hfin_piece : ∀ X : P,
      ({ t : ℝ | ((1 : ℝ) - (m X : ℝ)) * t = (K : ℝ) + (v X : ℝ) }).Finite := by
    intro X
    by_cases hm1 : m X = 1
    · have hemp : { t : ℝ | ((1 : ℝ) - (m X : ℝ)) * t = (K : ℝ) + (v X : ℝ) } = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, hm1, Rat.cast_one, sub_self, zero_mul,
          Set.mem_empty_iff_false, iff_false]
        linarith [hK_gt X]
      rw [hemp]; exact Set.finite_empty
    · have hmR : (1 : ℝ) - (m X : ℝ) ≠ 0 := by
        intro h
        have h1 : ((m X : ℚ) : ℝ) = (1 : ℚ) := by push_cast; linarith
        exact hm1 (Rat.cast_injective h1)
      have hss : ({ t : ℝ | ((1 : ℝ) - (m X : ℝ)) * t = (K : ℝ) + (v X : ℝ) }).Subsingleton := by
        intro t₁ ht₁ t₂ ht₂
        have : ((1 : ℝ) - (m X : ℝ)) * (t₁ - t₂) = 0 := by
          simp only [Set.mem_ofPred_eq] at ht₁ ht₂
          linarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hmR
        · linarith
      exact hss.finite
  have hIoo_fin : (Set.Ioo (K : ℝ) ((K : ℝ) + 1)).Finite :=
    (Set.finite_iUnion hfin_piece).subset hIoo_sub
  exact (real_Ioo_infinite (by linarith : (K : ℝ) < (K : ℝ) + 1)) hIoo_fin

/-! ### Projection of Polinear Sets and Single-Component Simplicity -/

/-- Projecting a polinear set in `ℝ^(n + q)` onto the first `n` coordinates yields a polinear
set in `ℝ^n`. -/
theorem IsPolinear.projLeft {n q : ℕ} {L : Set (Fin (n + q) → ℝ)} (hL : IsPolinear L) :
    IsPolinear { x : Fin n → ℝ | ∃ y : Fin q → ℝ, Fin.append x y ∈ L } := by
  induction q with
  | zero =>
    convert hL using 1
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy⟩
      convert hy using 1
      ext i
      exact (Fin.append_left x y i).symm
    · intro hx
      refine ⟨Fin.elim0, ?_⟩
      convert hx using 1
      ext i
      exact Fin.append_left x Fin.elim0 i
  | succ q ih =>
    have hrem : IsPolinear (arxiv_2607_05701.removeCoord (Fin.last (n + q)) L) :=
      hL.removeCoord (Fin.last (n + q))
    have hproj := ih hrem
    convert hproj using 1
    ext x
    simp only [Set.mem_ofPred_eq, mem_removeCoord_iff]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨Fin.init y, y (Fin.last q), ?_⟩
      convert hy using 1
      ext k
      refine Fin.addCases (m := n) (n := q + 1) (fun i ↦ ?_) (fun j ↦ ?_) k
      · have hlt : (Fin.castAdd (q + 1) i : Fin (n + q + 1)) =
            (Fin.last (n + q)).succAbove (Fin.castAdd q i) := by
          ext; simp [Fin.succAbove_last]
        rw [hlt, Fin.insertNth_apply_succAbove, Fin.append_left]
        rw [← hlt, Fin.append_left]
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · have heql : Fin.natAdd n (Fin.last q) = Fin.last (n + q) := by ext; simp
          rw [heql, Fin.insertNth_apply_same, ← heql, Fin.append_right]
        · have heqc : Fin.natAdd n j'.castSucc =
              (Fin.last (n + q)).succAbove (Fin.natAdd n j') := by
            ext; simp [Fin.succAbove_last]
          rw [heqc, Fin.insertNth_apply_succAbove, Fin.append_right, ← heqc, Fin.append_right]
          rfl
    · rintro ⟨y', r, hy⟩
      refine ⟨Fin.snoc y' r, ?_⟩
      convert hy using 1
      ext k
      refine Fin.addCases (m := n) (n := q + 1) (fun i ↦ ?_) (fun j ↦ ?_) k
      · have hlt : (Fin.castAdd (q + 1) i : Fin (n + q + 1)) =
            (Fin.last (n + q)).succAbove (Fin.castAdd q i) := by
          ext; simp [Fin.succAbove_last]
        rw [Fin.append_left, hlt, Fin.insertNth_apply_succAbove, Fin.append_left]
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · have heql : Fin.natAdd n (Fin.last q) = Fin.last (n + q) := by ext; simp
          rw [Fin.append_right, Fin.snoc_last, heql, Fin.insertNth_apply_same]
        · have heqc : Fin.natAdd n j'.castSucc =
              (Fin.last (n + q)).succAbove (Fin.natAdd n j') := by
            ext; simp [Fin.succAbove_last]
          rw [Fin.append_right, Fin.snoc_castSucc, heqc, Fin.insertNth_apply_succAbove,
            Fin.append_right]

/-- Core theorem for `thm:mixed-functions`: if the graph of a partial function
`f : ℝ^n →. ℝ^q` is a single polinear set `C + b + M`, then `f` is simple (with polinear,
hence semi-polinear, domain). -/
private theorem isSimple_of_isPolinear_graph {n q : ℕ} (f : (Fin n → ℝ) →. (Fin q → ℝ))
    (hG : IsPolinear (graphSet f)) : IsSimple f := by
  classical
  have hDom_pol : IsPolinear f.Dom := by
    have hDom_eq : f.Dom = { x : Fin n → ℝ | ∃ y : Fin q → ℝ, Fin.append x y ∈ graphSet f } := by
      ext x
      simp only [PFun.mem_dom, Set.mem_ofPred_eq, append_mem_graphSet_iff]
    rw [hDom_eq]
    exact hG.projLeft
  rw [isPolinear_iff] at hG
  rcases hG with ⟨C, b, M, hCpoly, hCcube, ⟨c₀, hc₀⟩, _, hG_eq⟩
  let b_x : Fin n → ℤ := fun i ↦ b (Fin.castAdd q i)
  let b_y : Fin q → ℤ := fun j ↦ b (Fin.natAdd n j)
  -- Step 1: `C` is the graph of a partial function `g : ℝ^n →. ℝ^q`, hence `ℚ`-linear.
  have hC_fun : ∀ (cx : Fin n → ℝ) (cy₁ cy₂ : Fin q → ℝ),
      Fin.append cx cy₁ ∈ C → Fin.append cx cy₂ ∈ C → cy₁ = cy₂ := by
    intro cx cy₁ cy₂ h₁ h₂
    have hm1 : Fin.append cx cy₁ + intVecToReal b ∈ graphSet f := by
      rw [hG_eq]; exact ⟨Fin.append cx cy₁, h₁, 0, M.zero_mem, by simp⟩
    have hm2 : Fin.append cx cy₂ + intVecToReal b ∈ graphSet f := by
      rw [hG_eq]; exact ⟨Fin.append cx cy₂, h₂, 0, M.zero_mem, by simp⟩
    have hf1 : cy₁ + intVecToReal b_y ∈ f (cx + intVecToReal b_x) := by
      have h := mem_graphSet_iff.mp hm1
      have hl : (fun i ↦ (Fin.append cx cy₁ + intVecToReal b) (Fin.castAdd q i)) =
          cx + intVecToReal b_x := by ext i; simp [Fin.append_left, b_x, intVecToReal_apply]
      have hr : (fun j ↦ (Fin.append cx cy₁ + intVecToReal b) (Fin.natAdd n j)) =
          cy₁ + intVecToReal b_y := by ext j; simp [Fin.append_right, b_y, intVecToReal_apply]
      rwa [hl, hr] at h
    have hf2 : cy₂ + intVecToReal b_y ∈ f (cx + intVecToReal b_x) := by
      have h := mem_graphSet_iff.mp hm2
      have hl : (fun i ↦ (Fin.append cx cy₂ + intVecToReal b) (Fin.castAdd q i)) =
          cx + intVecToReal b_x := by ext i; simp [Fin.append_left, b_x, intVecToReal_apply]
      have hr : (fun j ↦ (Fin.append cx cy₂ + intVecToReal b) (Fin.natAdd n j)) =
          cy₂ + intVecToReal b_y := by ext j; simp [Fin.append_right, b_y, intVecToReal_apply]
      rwa [hl, hr] at h
    have heq := Part.mem_unique hf1 hf2
    ext j
    have hj := congr_fun heq j
    simp only [Pi.add_apply] at hj
    linarith
  let g : (Fin n → ℝ) →. (Fin q → ℝ) := fun cx ↦
    ⟨∃ cy, Fin.append cx cy ∈ C, fun h ↦ h.choose⟩
  have hG_g : graphSet g = C := by
    ext w
    rw [mem_graphSet_iff]
    constructor
    · rintro ⟨hd, hget⟩
      have hspec : Fin.append (fun i ↦ w (Fin.castAdd q i)) hd.choose ∈ C := hd.choose_spec
      have hch : hd.choose = fun j ↦ w (Fin.natAdd n j) := hget
      rw [hch, append_left_right_eq] at hspec
      exact hspec
    · intro hw
      have hd : ∃ cy, Fin.append (fun i ↦ w (Fin.castAdd q i)) cy ∈ C :=
        ⟨fun j ↦ w (Fin.natAdd n j), by rwa [append_left_right_eq]⟩
      refine ⟨hd, ?_⟩
      exact hC_fun _ _ _ hd.choose_spec (by rwa [append_left_right_eq])
  have hg_lin := (isQLinear_of_isPolyhedralConvex_graph g (hG_g.symm ▸ hCpoly)).2
  rw [isQLinear_iff] at hg_lin
  rcases hg_lin with ⟨A, β, hAβ⟩
  have hC_eq : ∀ (cx : Fin n → ℝ) (cy : Fin q → ℝ),
      Fin.append cx cy ∈ C → cy = ratMatToReal A *ᵥ cx + ratVecToReal β := by
    intro cx cy hmem
    have hmem_g : cy ∈ g cx := by
      have : Fin.append cx cy ∈ graphSet g := hG_g.symm ▸ hmem
      exact append_mem_graphSet_iff.mp this
    exact Part.mem_unique hmem_g (hAβ cx ((PFun.mem_dom g cx).mpr ⟨cy, hmem_g⟩))
  -- Step 2: `M` is the graph of a stable partial function `h : ℝ^n →. ℝ^q`, hence `ℚ`-linear.
  have hM_fun : ∀ (mx : Fin n → ℤ) (my₁ my₂ : Fin q → ℤ),
      Fin.append mx my₁ ∈ M → Fin.append mx my₂ ∈ M → my₁ = my₂ := by
    intro mx my₁ my₂ h₁ h₂
    have hm1 : c₀ + intVecToReal (b + Fin.append mx my₁) ∈ graphSet f := by
      rw [hG_eq]; exact ⟨c₀, hc₀, Fin.append mx my₁, h₁, rfl⟩
    have hm2 : c₀ + intVecToReal (b + Fin.append mx my₂) ∈ graphSet f := by
      rw [hG_eq]; exact ⟨c₀, hc₀, Fin.append mx my₂, h₂, rfl⟩
    let c₀_x : Fin n → ℝ := fun i ↦ c₀ (Fin.castAdd q i)
    let c₀_y : Fin q → ℝ := fun j ↦ c₀ (Fin.natAdd n j)
    have hf1 : c₀_y + intVecToReal (b_y + my₁) ∈ f (c₀_x + intVecToReal (b_x + mx)) := by
      have h := mem_graphSet_iff.mp hm1
      have hl : (fun i ↦ (c₀ + intVecToReal (b + Fin.append mx my₁)) (Fin.castAdd q i)) =
          c₀_x + intVecToReal (b_x + mx) := by
        ext i; simp [c₀_x, b_x, Fin.append_left, intVecToReal_apply]
      have hr : (fun j ↦ (c₀ + intVecToReal (b + Fin.append mx my₁)) (Fin.natAdd n j)) =
          c₀_y + intVecToReal (b_y + my₁) := by
        ext j; simp [c₀_y, b_y, Fin.append_right, intVecToReal_apply]
      rwa [hl, hr] at h
    have hf2 : c₀_y + intVecToReal (b_y + my₂) ∈ f (c₀_x + intVecToReal (b_x + mx)) := by
      have h := mem_graphSet_iff.mp hm2
      have hl : (fun i ↦ (c₀ + intVecToReal (b + Fin.append mx my₂)) (Fin.castAdd q i)) =
          c₀_x + intVecToReal (b_x + mx) := by
        ext i; simp [c₀_x, b_x, Fin.append_left, intVecToReal_apply]
      have hr : (fun j ↦ (c₀ + intVecToReal (b + Fin.append mx my₂)) (Fin.natAdd n j)) =
          c₀_y + intVecToReal (b_y + my₂) := by
        ext j; simp [c₀_y, b_y, Fin.append_right, intVecToReal_apply]
      rwa [hl, hr] at h
    have heq := Part.mem_unique hf1 hf2
    ext j
    have hj := congr_fun heq j
    simp only [Pi.add_apply, intVecToReal_apply, Int.cast_add] at hj
    have hR : (my₁ j : ℝ) = (my₂ j : ℝ) := by linarith
    exact_mod_cast hR
  let hDomPred (d : Fin n → ℝ) : Prop :=
    ∃ (mx : Fin n → ℤ) (my : Fin q → ℤ), intVecToReal mx = d ∧ Fin.append mx my ∈ M
  let h : (Fin n → ℝ) →. (Fin q → ℝ) := fun d ↦
    ⟨hDomPred d, fun hd ↦ intVecToReal hd.choose_spec.choose⟩
  have hmem_h : ∀ (d : Fin n → ℝ) (y : Fin q → ℝ),
      y ∈ h d ↔ ∃ (mx : Fin n → ℤ) (my : Fin q → ℤ),
        intVecToReal mx = d ∧ intVecToReal my = y ∧ Fin.append mx my ∈ M := by
    intro d y
    constructor
    · rintro ⟨hd, rfl⟩
      exact ⟨hd.choose, hd.choose_spec.choose, hd.choose_spec.choose_spec.1, rfl,
        hd.choose_spec.choose_spec.2⟩
    · rintro ⟨mx, my, rfl, rfl, hmM⟩
      have hd : hDomPred (intVecToReal mx) := ⟨mx, my, rfl, hmM⟩
      refine ⟨hd, ?_⟩
      have hmx : hd.choose = mx := intVecToReal_injective hd.choose_spec.choose_spec.1
      have hmem2 : Fin.append mx hd.choose_spec.choose ∈ M := by
        convert hd.choose_spec.choose_spec.2 using 2
        exact hmx.symm
      have hmy : hd.choose_spec.choose = my := hM_fun mx _ my hmem2 hmM
      change intVecToReal hd.choose_spec.choose = intVecToReal my
      rw [hmy]
  have hstab : IsStableByAdd h := by
    rw [isStableByAdd_iff]
    intro a₁ y₁ a₂ y₂ h₁ h₂
    rcases (hmem_h a₁ y₁).mp h₁ with ⟨mx₁, my₁, rfl, rfl, hm₁⟩
    rcases (hmem_h a₂ y₂).mp h₂ with ⟨mx₂, my₂, rfl, rfl, hm₂⟩
    rw [← intVecToReal_add, ← intVecToReal_add, hmem_h]
    refine ⟨mx₁ + mx₂, my₁ + my₂, rfl, rfl, ?_⟩
    have hsum : Fin.append (mx₁ + mx₂) (my₁ + my₂) = Fin.append mx₁ my₁ + Fin.append mx₂ my₂ := by
      ext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp [Fin.append_left]
      · simp [Fin.append_right]
    rw [hsum]
    exact M.add_mem hm₁ hm₂
  have hrat : ∀ a y, y ∈ h a → a ∈ rationalVecSet n ∧ y ∈ rationalVecSet q := by
    intro a y hy
    rcases (hmem_h a y).mp hy with ⟨mx, my, rfl, rfl, _⟩
    exact ⟨intVecToReal_mem_rationalVecSet mx, intVecToReal_mem_rationalVecSet my⟩
  rcases prop_stable h hstab hrat with ⟨B, hB⟩
  have hM_eq : ∀ (mx : Fin n → ℤ) (my : Fin q → ℤ),
      Fin.append mx my ∈ M → intVecToReal my = ratMatToReal B *ᵥ intVecToReal mx := by
    intro mx my hmM
    have hmem : intVecToReal my ∈ h (intVecToReal mx) :=
      (hmem_h _ _).mpr ⟨mx, my, rfl, rfl, hmM⟩
    exact Part.mem_unique hmem (hB _ ((PFun.mem_dom h _).mpr ⟨_, hmem⟩))
  -- Step 3: Combine `g` and `h` to obtain `f(c + z) = α + A c + B z`.
  rw [isSimple_iff]
  refine ⟨hDom_pol.isSemiPolinear, β + intVecToRat b_y - B *ᵥ intVecToRat b_x, A, B,
    fun c z hc hcz ↦ ?_⟩
  rcases (PFun.mem_dom f _).mp hcz with ⟨y, hy⟩
  have hG_mem : Fin.append (c + intVecToReal z) y ∈ graphSet f := append_mem_graphSet_iff.mpr hy
  rw [hG_eq] at hG_mem
  rcases hG_mem with ⟨c', hc', m, hmM, hEq⟩
  let c'_x : Fin n → ℝ := fun i ↦ c' (Fin.castAdd q i)
  let c'_y : Fin q → ℝ := fun j ↦ c' (Fin.natAdd n j)
  let m_x : Fin n → ℤ := fun i ↦ m (Fin.castAdd q i)
  let m_y : Fin q → ℤ := fun j ↦ m (Fin.natAdd n j)
  have hc'_x_cube : c'_x ∈ unitCube n := by
    rw [mem_unitCube_iff]
    intro i
    exact (mem_unitCube_iff.mp (hCcube hc')) (Fin.castAdd q i)
  have hx_eq : c + intVecToReal z = c'_x + intVecToReal (b_x + m_x) := by
    ext i
    have hi := congr_fun hEq (Fin.castAdd q i)
    simpa [Fin.append_left, c'_x, b_x, m_x, intVecToReal_apply] using hi
  have huniq := eq_of_unitCube_add_intVecToReal hc hc'_x_cube hx_eq
  have hc_eq : c = c'_x := huniq.1
  have hz_eq : z = b_x + m_x := huniq.2
  have hc'_app : Fin.append c'_x c'_y ∈ C := by rwa [append_left_right_eq]
  have hm_app : Fin.append m_x m_y ∈ M := by rwa [append_left_right_eq]
  have hcy_val : c'_y = ratMatToReal A *ᵥ c + ratVecToReal β := by
    rw [hc_eq]; exact hC_eq c'_x c'_y hc'_app
  have hmy_val : intVecToReal m_y = ratMatToReal B *ᵥ intVecToReal m_x := hM_eq m_x m_y hm_app
  have hy_eq : y = ratVecToReal (β + intVecToRat b_y - B *ᵥ intVecToRat b_x) +
      ratMatToReal A *ᵥ c + ratMatToReal B *ᵥ intVecToReal z := by
    ext j
    have hj := congr_fun hEq (Fin.natAdd n j)
    have hcy_j := congr_fun hcy_val j
    have hmy_j := congr_fun hmy_val j
    have hBz : (ratMatToReal B *ᵥ intVecToReal z) j =
        (ratMatToReal B *ᵥ intVecToReal b_x) j + (ratMatToReal B *ᵥ intVecToReal m_x) j := by
      simp only [hz_eq, Matrix.mulVec, dotProduct, ratMatToReal_apply, intVecToReal_apply,
        Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
    have hBb : ((B *ᵥ intVecToRat b_x) j : ℝ) = (ratMatToReal B *ᵥ intVecToReal b_x) j := by
      simp [Matrix.mulVec, dotProduct, ratMatToReal_apply, intVecToReal_apply, intVecToRat_apply]
    simp only [Fin.append_right, Pi.add_apply, intVecToReal_apply, Int.cast_add, c'_y,
      m_y, ratVecToReal_apply] at hj hcy_j hmy_j
    simp only [Pi.add_apply, ratVecToReal_apply, Pi.sub_apply, Rat.cast_sub, Rat.cast_add,
      intVecToRat_apply, Rat.cast_intCast, b_y, hBb, hBz]
    linarith
  rwa [← hy_eq]

/-! ### Definability of Mixed-Linear Graphs -/

/-- Every mixed-linear partial function `f : ℝ^n →. ℝ^q` on a mixed-definable domain has a
mixed-definable graph. -/
private theorem isMixedDefinable_graph_of_isMixedLinear {n q : ℕ}
    {f : (Fin n → ℝ) →. (Fin q → ℝ)} (hdom : IsMixedDefinable f.Dom)
    (hlin : IsMixedLinear f) : IsMixedDefinable (graphSet f) := by
  rw [isMixedLinear_iff] at hlin
  rcases hlin with ⟨M, N, v, hMNv⟩
  have hdom_pre :
      (∅ : Set ℝ).Definable mixedLang
        { w : Fin (n + q) → ℝ | (fun i ↦ w (Fin.castAdd q i)) ∈ f.Dom } :=
    (isMixedDefinable_iff.mp hdom).preimage_comp (Fin.castAdd q)
  -- Characterize the mixed-linear equation via an existential integer floor vector `z : Fin n → ℝ`.
  let floorEqSet : Set (Fin (n + q) ⊕ Fin n → ℝ) :=
    { u |
      (∀ i : Fin n, (∃ k : ℤ, (k : ℝ) = u (Sum.inr i)) ∧
        u (Sum.inr i) ≤ u (Sum.inl (Fin.castAdd q i)) ∧
        u (Sum.inl (Fin.castAdd q i)) < u (Sum.inr i) + 1) ∧
      (∀ j : Fin q,
        u (Sum.inl (Fin.natAdd n j)) =
          (∑ i : Fin n, (M j i : ℝ) * u (Sum.inl (Fin.castAdd q i))) +
          (∑ i : Fin n, (N j i : ℝ) * u (Sum.inr i)) + (v j : ℝ)) }
  have hfloor_def : (∅ : Set ℝ).Definable mixedLang floorEqSet := by
    have hfl_coord : ∀ i : Fin n,
        (∅ : Set ℝ).Definable mixedLang
          { u : Fin (n + q) ⊕ Fin n → ℝ |
            (∃ k : ℤ, (k : ℝ) = u (Sum.inr i)) ∧
            u (Sum.inr i) ≤ u (Sum.inl (Fin.castAdd q i)) ∧
            u (Sum.inl (Fin.castAdd q i)) < u (Sum.inr i) + 1 } := by
      intro i
      rw [Set.empty_definable_iff]
      let ti : mixedLang.Term ((Fin (n + q) ⊕ Fin n) ⊕ Fin 0) :=
        Term.var (Sum.inl (Sum.inr i))
      let tx : mixedLang.Term ((Fin (n + q) ⊕ Fin n) ⊕ Fin 0) :=
        Term.var (Sum.inl (Sum.inl (Fin.castAdd q i)))
      refine ⟨mixedIsInt ti ⊓ mixedLe ti tx ⊓
        (mixedLe tx (mixedAdd ti mixedOne) ⊓ ∼(mixedLe (mixedAdd ti mixedOne) tx)), ?_⟩
      ext u
      simp only [Set.mem_ofPred_eq, Formula.Realize, BoundedFormula.realize_inf,
        BoundedFormula.realize_not, realize_mixedIsInt, realize_mixedLe, realize_mixedAdd,
        realize_mixedOne, Term.realize_var, Sum.elim_inl, ti, tx, lt_iff_le_not_ge, and_assoc]
    have hfl_all : (∅ : Set ℝ).Definable mixedLang
        { u : Fin (n + q) ⊕ Fin n → ℝ |
          ∀ i : Fin n, (∃ k : ℤ, (k : ℝ) = u (Sum.inr i)) ∧
            u (Sum.inr i) ≤ u (Sum.inl (Fin.castAdd q i)) ∧
            u (Sum.inl (Fin.castAdd q i)) < u (Sum.inr i) + 1 } := by
      convert Set.definable_iInter_of_finite hfl_coord using 1
      ext u; simp
    -- Express the affine equations as a polyhedral set in `ℝ^(n + q + n)`, then pull back.
    let e : Fin (n + q) ⊕ Fin n ≃ Fin (n + q + n) := finSumFinEquiv
    let eqCs : List (LinConstraint (n + q + n)) :=
      (List.finRange q).map fun j ↦
        ⟨fun p ↦ match e.symm p with
          | Sum.inl k =>
            Fin.addCases (fun i ↦ M j i) (fun j' ↦ if j' = j then -1 else 0) k
          | Sum.inr i => N j i,
         .eq, -v j⟩
    have hpoly : IsPolyhedralConvex (polyhedralSolutionSet eqCs) :=
      isPolyhedralConvex_iff.mpr ⟨eqCs, rfl⟩
    have heq_mixed : (∅ : Set ℝ).Definable mixedLang (polyhedralSolutionSet eqCs) :=
      isMixedDefinable_iff.mp hpoly.realAddDefinable.isMixedDefinable
    have heq_all : (∅ : Set ℝ).Definable mixedLang
        { u : Fin (n + q) ⊕ Fin n → ℝ |
          ∀ j : Fin q,
            u (Sum.inl (Fin.natAdd n j)) =
              (∑ i : Fin n, (M j i : ℝ) * u (Sum.inl (Fin.castAdd q i))) +
              (∑ i : Fin n, (N j i : ℝ) * u (Sum.inr i)) + (v j : ℝ) } := by
      convert heq_mixed.preimage_comp e.symm using 1
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_polyhedralSolutionSet_iff, eqCs,
        List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
        LinConstraint.holds_iff, CmpOp.eval_eq, Rat.cast_neg]
      refine forall_congr' fun j ↦ ?_
      have hsum :
          ∑ p : Fin (n + q + n),
            (((match e.symm p with
              | Sum.inl k => Fin.addCases (fun i ↦ M j i) (fun j' ↦ if j' = j then -1 else 0) k
              | Sum.inr i => N j i) : ℚ) : ℝ) * (u ∘ e.symm) p =
          (∑ i : Fin n, (M j i : ℝ) * u (Sum.inl (Fin.castAdd q i))) -
          u (Sum.inl (Fin.natAdd n j)) + (∑ i : Fin n, (N j i : ℝ) * u (Sum.inr i)) := by
        simp only [Function.comp_apply]
        rw [Fintype.sum_equiv e.symm _
          (fun s : Fin (n + q) ⊕ Fin n ↦
            (((match s with
              | Sum.inl k => Fin.addCases (fun i ↦ M j i) (fun j' ↦ if j' = j then -1 else 0) k
              | Sum.inr i => N j i) : ℚ) : ℝ) * u s) (fun _ ↦ rfl)]
        rw [Fintype.sum_sum_type, Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right]
        have hmid :
            ∑ j' : Fin q, (((if j' = j then (-1 : ℚ) else 0) : ℚ) : ℝ) *
              u (Sum.inl (Fin.natAdd n j')) = -u (Sum.inl (Fin.natAdd n j)) := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hj'; simp [hj']
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hmid]
        ring
      rw [hsum]
      constructor <;> intro h <;> linarith
    exact hfl_all.inter heq_all
  have hex := hfloor_def.exists_of_finite
  rw [isMixedDefinable_iff]
  convert hdom_pre.inter hex using 1
  ext w
  simp only [mem_graphSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, floorEqSet,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro hw
    have hdom_w : (fun i ↦ w (Fin.castAdd q i)) ∈ f.Dom := (PFun.mem_dom f _).mpr ⟨_, hw⟩
    refine ⟨hdom_w, intVecToReal (vecFloor (fun i ↦ w (Fin.castAdd q i))), ?_, ?_⟩
    · intro i
      refine ⟨⟨⌊w (Fin.castAdd q i)⌋, by simp [intVecToReal_apply]⟩, ?_, ?_⟩
      · simp only [intVecToReal_apply, vecFloor_apply]
        exact Int.floor_le (w (Fin.castAdd q i))
      · simp only [intVecToReal_apply, vecFloor_apply]
        exact Int.lt_floor_add_one (w (Fin.castAdd q i))
    · intro j
      have heq := Part.mem_unique hw (hMNv _ hdom_w)
      have hj := congr_fun heq j
      simpa only [Pi.add_apply, Matrix.mulVec, dotProduct, ratMatToReal_apply,
        ratVecToReal_apply] using hj
  · rintro ⟨hdom_w, z, hz_fl, hz_eq⟩
    have hz_is_floor : z = intVecToReal (vecFloor (fun i ↦ w (Fin.castAdd q i))) := by
      ext i
      rcases (hz_fl i).1 with ⟨k, hk⟩
      have h1 := (hz_fl i).2.1
      have h2 := (hz_fl i).2.2
      rw [← hk] at h1 h2
      have hk_eq : k = ⌊w (Fin.castAdd q i)⌋ := (Int.floor_eq_iff.mpr ⟨h1, h2⟩).symm
      rw [← hk, hk_eq, intVecToReal_apply, vecFloor_apply]
    have hmem := hMNv (fun i ↦ w (Fin.castAdd q i)) hdom_w
    have hy_eq : (fun j ↦ w (Fin.natAdd n j)) =
        ratMatToReal M *ᵥ (fun i ↦ w (Fin.castAdd q i)) +
        ratMatToReal N *ᵥ intVecToReal (vecFloor (fun i ↦ w (Fin.castAdd q i))) +
        ratVecToReal v := by
      ext j
      have hj := hz_eq j
      rw [hz_is_floor] at hj
      simpa only [Pi.add_apply, Matrix.mulVec, dotProduct, ratMatToReal_apply,
        ratVecToReal_apply] using hj
    rwa [hy_eq]

/-! ### Theorem `thm:mixed-functions` and Corollary `thm:mixed-pw` -/

/-- **Theorem `thm:mixed-functions` (Section 5.5, `main.tex:696-791`).**
A partial function `f : ℝ^n →. ℝ^q` is definable in `FO(ℝ, ℤ, +, ≤)` if and only if it is
piecewise-simple. -/
theorem thm_mixed_functions {n q : ℕ} (f : (Fin n → ℝ) →. (Fin q → ℝ)) :
    IsMixedDefinableFun f ↔ IsPiecewiseSimple f := by
  classical
  rw [isMixedDefinableFun_iff, isPiecewiseSimple_iff]
  constructor
  · intro hf
    rw [thm_mixed_sets, isSemiPolinear_iff] at hf
    rcases hf with ⟨Lset, hfin, hP, hgraph_eq⟩
    let : Fintype Lset := hfin.fintype
    let e : Fin (Fintype.card Lset) ≃ Lset := (Fintype.equivFin Lset).symm
    let G : Fin (Fintype.card Lset) → Set ((Fin n → ℝ) × (Fin q → ℝ)) :=
      fun idx ↦ { p | Fin.append p.1 p.2 ∈ (e idx).1 }
    have hf_graph : f.graph = ⋃ idx, G idx := by
      ext ⟨x, y⟩
      simp only [PFun.graph, Set.mem_ofPred_eq, Set.mem_iUnion, G]
      rw [← append_mem_graphSet_iff, hgraph_eq, Set.mem_sUnion]
      constructor
      · rintro ⟨L, hL, hmem⟩
        exact ⟨e.symm ⟨L, hL⟩, by simpa using hmem⟩
      · rintro ⟨idx, hmem⟩
        exact ⟨(e idx).1, (e idx).2, hmem⟩
    have hdecomp := graph_union_to_dom_union f G hf_graph
    let D : Fin (Fintype.card Lset) → Set (Fin n → ℝ) := fun idx ↦ domOfGraph (G idx)
    have hD_sub : ∀ idx, D idx ⊆ f.Dom := hdecomp.1
    have hD_graph_pol : ∀ idx, IsPolinear (graphSet (f.restrict (hD_sub idx))) := by
      intro idx
      have heq_set : graphSet (f.restrict (hD_sub idx)) = (e idx).1 := by
        ext w
        have hgi := hdecomp.2.2 idx (hD_sub idx)
        have h1 : w ∈ graphSet (f.restrict (hD_sub idx)) ↔
            ((fun i ↦ w (Fin.castAdd q i)), (fun j ↦ w (Fin.natAdd n j))) ∈
              (f.restrict (hD_sub idx)).graph := by
          rw [mem_graphSet_iff]; rfl
        rw [h1, ← hgi]
        simp only [G, Set.mem_ofPred_eq, append_left_right_eq]
      rw [heq_set]
      exact hP (e idx).1 (e idx).2
    have hD_simple : ∀ idx, IsSimple (f.restrict (hD_sub idx)) := fun idx ↦
      isSimple_of_isPolinear_graph (f.restrict (hD_sub idx)) (hD_graph_pol idx)
    have hD_sp : ∀ idx, IsSemiPolinear (D idx) := fun idx ↦ by
      have hs := (isSimple_restrict_iff (hD_sub idx)).mp (hD_simple idx)
      exact hs.1
    rcases exists_disjoint_partition_of_finite_cover
      (fun S : Set (Fin n → ℝ) ↦ IsSemiPolinear S)
      (IsSemiPolinear.empty n)
      (fun _ _ h₁ h₂ ↦ h₁.union h₂)
      (fun _ _ h₁ h₂ ↦ h₁.sdiff h₂)
      D hD_sp with ⟨P, hP_part, hP_sp, hP_sub⟩
    rw [← hdecomp.2.1] at hP_part
    refine ⟨P, hP_part, fun X hX ↦ ?_⟩
    rcases hP_sub X hX with ⟨idx, hX_sub⟩
    have hs_idx := (isSimple_restrict_iff (hD_sub idx)).mp (hD_simple idx)
    rw [isSimple_restrict_iff]
    rcases hs_idx.2 with ⟨α, A, B, hAB⟩
    exact ⟨hP_sp X hX, α, A, B, fun c z hc hcz ↦ hAB c z hc (hX_sub hcz)⟩
  · rintro ⟨P, hP, hsimp⟩
    have hP_fp := isFinitePartition_iff.mp hP
    have hgraph_eq : graphSet f = ⋃ X ∈ P,
        { w : Fin (n + q) → ℝ |
          (fun i ↦ w (Fin.castAdd q i)) ∈ X ∧
          (fun j ↦ w (Fin.natAdd n j)) ∈ f (fun i ↦ w (Fin.castAdd q i)) } := by
      ext w
      simp only [mem_graphSet_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      constructor
      · intro hw
        have hdom : (fun i ↦ w (Fin.castAdd q i)) ∈ f.Dom := (PFun.mem_dom f _).mpr ⟨_, hw⟩
        rw [← hP_fp.2.2.2, Set.mem_sUnion] at hdom
        rcases hdom with ⟨X, hXP, hxX⟩
        exact ⟨X, hXP, hxX, hw⟩
      · rintro ⟨_, _, _, hw⟩
        exact hw
    rw [hgraph_eq, isMixedDefinable_iff]
    let : Fintype P := hP_fp.1.fintype
    have : (⋃ X ∈ P, { w : Fin (n + q) → ℝ |
          (fun i ↦ w (Fin.castAdd q i)) ∈ X ∧
          (fun j ↦ w (Fin.natAdd n j)) ∈ f (fun i ↦ w (Fin.castAdd q i)) }) =
        ⋃ X : P, graphSet (f.restrict (hP.subset_of_mem X.2)) := by
      ext w
      simp only [Set.mem_iUnion, mem_graphSet_iff, PFun.mem_restrict, Set.mem_ofPred_eq,
        Subtype.exists, exists_prop]
    rw [this]
    refine Set.definable_iUnion_of_finite fun X ↦ ?_
    have hsX := hsimp X.1 X.2
    have hdomX : IsMixedDefinable (f.restrict (hP.subset_of_mem X.2)).Dom := by
      rw [thm_mixed_sets]
      exact (isSimple_iff.mp hsX).1
    exact isMixedDefinable_iff.mp (isMixedDefinable_graph_of_isMixedLinear hdomX hsX.isMixedLinear)

/-- **Corollary `thm:mixed-pw` (Section 5.5, `main.tex:793-802`).**
A partial function `f : ℝ^n →. ℝ^q` is definable in `FO(ℝ, ℤ, +, ≤)` if and only if it is
`FO(ℝ, ℤ, +, ≤)`-piecewise mixed-linear. -/
theorem thm_mixed_pw {n q : ℕ} (f : (Fin n → ℝ) →. (Fin q → ℝ)) :
    IsMixedDefinableFun f ↔ IsPiecewiseMixedLinear f := by
  classical
  constructor
  · intro hf
    rw [thm_mixed_functions, isPiecewiseSimple_iff] at hf
    rcases hf with ⟨P, hP, hsimp⟩
    rw [isPiecewiseMixedLinear_iff]
    have hP_def : IsDefinablePartition mixedLang P f.Dom := by
      rw [isDefinablePartition_iff]
      refine ⟨hP, fun X hX ↦ ?_⟩
      have hsp : IsSemiPolinear X := ((isSimple_restrict_iff (hP.subset_of_mem hX)).mp
        (hsimp X hX)).1
      exact isMixedDefinable_iff.mp (thm_mixed_sets.mpr hsp)
    exact ⟨P, hP_def, fun X hX ↦ (hsimp X hX).isMixedLinear⟩
  · intro hf
    rw [isPiecewiseMixedLinear_iff] at hf
    rcases hf with ⟨P, hP, hml⟩
    rw [isMixedDefinableFun_iff]
    have hP_fp := isFinitePartition_iff.mp hP.isFinitePartition
    have hP_def := (isDefinablePartition_iff.mp hP).2
    have hgraph_eq : graphSet f = ⋃ X ∈ P,
        { w : Fin (n + q) → ℝ |
          (fun i ↦ w (Fin.castAdd q i)) ∈ X ∧
          (fun j ↦ w (Fin.natAdd n j)) ∈ f (fun i ↦ w (Fin.castAdd q i)) } := by
      ext w
      simp only [mem_graphSet_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      constructor
      · intro hw
        have hdom : (fun i ↦ w (Fin.castAdd q i)) ∈ f.Dom := (PFun.mem_dom f _).mpr ⟨_, hw⟩
        rw [← hP_fp.2.2.2, Set.mem_sUnion] at hdom
        rcases hdom with ⟨X, hXP, hxX⟩
        exact ⟨X, hXP, hxX, hw⟩
      · rintro ⟨_, _, _, hw⟩
        exact hw
    rw [hgraph_eq, isMixedDefinable_iff]
    let : Fintype P := hP_fp.1.fintype
    have : (⋃ X ∈ P, { w : Fin (n + q) → ℝ |
          (fun i ↦ w (Fin.castAdd q i)) ∈ X ∧
          (fun j ↦ w (Fin.natAdd n j)) ∈ f (fun i ↦ w (Fin.castAdd q i)) }) =
        ⋃ X : P, graphSet (f.restrict (hP.subset_of_mem X.2)) := by
      ext w
      simp only [Set.mem_iUnion, mem_graphSet_iff, PFun.mem_restrict, Set.mem_ofPred_eq,
        Subtype.exists, exists_prop]
    rw [this]
    refine Set.definable_iUnion_of_finite fun X ↦ ?_
    have hdomX : IsMixedDefinable (f.restrict (hP.subset_of_mem X.2)).Dom := by
      rw [PFun.dom_restrict, isMixedDefinable_iff]
      exact hP_def X.1 X.2
    exact isMixedDefinable_iff.mp
      (isMixedDefinable_graph_of_isMixedLinear hdomX (hml X.1 X.2))

/-! ### Non-Degenerate Intended-Domain Witnesses -/

/-- Non-degenerate real piecewise-linear witness: `x ↦ |x|` on `ℝ^1` is `FO(ℝ, +, ≤)`-definable
and `FO(ℝ, +, ≤)`-piecewise `ℚ`-linear (with non-trivial 2-piece partition `{x ≥ 0}`, `{x < 0}`). -/
theorem witness_real_abs_definable :
    let f : (Fin 1 → ℝ) →. (Fin 1 → ℝ) := PFun.lift fun x _ ↦ |x 0|
    IsRealAddDefinableFun f ∧ IsPiecewiseLinear addOrderLang f := by
  intro f
  have hpw : IsPiecewiseLinear addOrderLang f := by
    rw [isPiecewiseLinear_iff]
    let Xpos : Set (Fin 1 → ℝ) := { x | 0 ≤ x 0 }
    let Xneg : Set (Fin 1 → ℝ) := { x | x 0 < 0 }
    have hpos_def : (∅ : Set ℝ).Definable addOrderLang Xpos := by
      rw [Set.empty_definable_iff]
      exact ⟨addOrderLe addOrderZero (Term.var (Sum.inl 0)), by ext x; rfl⟩
    have hneg_def : (∅ : Set ℝ).Definable addOrderLang Xneg := by
      have : Xneg = Xposᶜ := by ext x; simp [Xneg, Xpos]
      rw [this]
      exact hpos_def.compl
    have hP_fp : IsFinitePartition ({Xpos, Xneg} : Set (Set (Fin 1 → ℝ))) f.Dom := by
      rw [isFinitePartition_iff]
      refine ⟨(Set.finite_singleton Xneg).insert Xpos, ?_, ?_, ?_⟩
      · rintro X (rfl | rfl)
        · exact ⟨fun _ ↦ 1, by simp [Xpos]⟩
        · exact ⟨fun _ ↦ -1, by simp [Xneg]⟩
      · intro X hX Y hY hne
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
        · exact absurd rfl hne
        · simp only [Function.onFun, id_eq, Set.disjoint_left]
          intro x hx1 hx2; simp only [Xpos, Xneg, Set.mem_ofPred_eq] at hx1 hx2; linarith
        · simp only [Function.onFun, id_eq, Set.disjoint_left]
          intro x hx1 hx2; simp only [Xpos, Xneg, Set.mem_ofPred_eq] at hx1 hx2; linarith
        · exact absurd rfl hne
      · ext x
        simp only [Set.mem_sUnion, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
          exists_eq_left, Xpos, Xneg, Set.mem_ofPred_eq, f, PFun.lift, PFun.mem_dom,
          Part.mem_some_iff, exists_eq, iff_true]
        exact le_or_gt 0 (x 0)
    have hP_dp : IsDefinablePartition addOrderLang {Xpos, Xneg} f.Dom :=
      isDefinablePartition_iff.mpr ⟨hP_fp, by rintro X (rfl | rfl); exacts [hpos_def, hneg_def]⟩
    refine ⟨{Xpos, Xneg}, hP_dp, fun X hX ↦ ?_⟩
    rw [isQLinear_restrict_iff]
    rcases hX with rfl | rfl
    · refine ⟨Matrix.of fun _ _ ↦ 1, 0, fun a ha ↦ ?_⟩
      simp only [Xpos, Set.mem_ofPred_eq] at ha
      simp only [f, PFun.lift, Part.mem_some_iff]
      ext j
      simp [Matrix.mulVec, dotProduct, ratMatToReal_apply, abs_of_nonneg ha]
    · refine ⟨Matrix.of fun _ _ ↦ -1, 0, fun a ha ↦ ?_⟩
      simp only [Xneg, Set.mem_ofPred_eq] at ha
      simp only [f, PFun.lift, Part.mem_some_iff]
      ext j
      simp [Matrix.mulVec, dotProduct, ratMatToReal_apply, abs_of_neg ha]
  exact ⟨(thm_real f).mpr hpw, hpw⟩

/-- Non-degenerate integer piecewise-linear witness: `x ↦ x / 2` (floor division by 2) on `ℤ^1`
is `FO(ℤ, +, ≤)`-definable and `FO(ℤ, +, ≤)`-piecewise `ℚ`-linear (with even/odd partition,
slope `1/2`, intercepts `0` and `-1/2`). -/
theorem witness_int_edivTwo_definable :
    let f : (Fin 1 → ℤ) →. (Fin 1 → ℤ) := PFun.lift fun x _ ↦ x 0 / 2
    IsIntAddDefinableFun f ∧ IsIntPiecewiseLinear addOrderLang f := by
  intro f
  have hpw : IsIntPiecewiseLinear addOrderLang f := by
    rw [isIntPiecewiseLinear_iff]
    let Xeven : Set (Fin 1 → ℤ) := { x | ∃ k : ℤ, x 0 = 2 * k }
    let Xodd : Set (Fin 1 → ℤ) := { x | ∃ k : ℤ, x 0 = 2 * k + 1 }
    have heven_def : (∅ : Set ℤ).Definable addOrderLang Xeven := by
      rw [Set.empty_definable_iff]
      refine ⟨((Term.var (Sum.inl 0)).bdEqual
        (addOrderAdd (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0)))).ex, ?_⟩
      ext x
      simp only [Set.mem_ofPred_eq, Formula.Realize, BoundedFormula.realize_ex,
        BoundedFormula.realize_bdEqual, realize_addOrderAdd_int, Term.realize_var, Sum.elim_inl,
        Sum.elim_inr, Xeven]
      exact exists_congr fun k ↦ by
        have hsn :
            Fin.snoc (α := fun _ ↦ ℤ) (@default (Fin 0 → ℤ) Unique.instInhabited) k 0 = k := by
          simpa using Fin.snoc_last (α := fun _ ↦ ℤ) k (@default (Fin 0 → ℤ) Unique.instInhabited)
        rw [hsn]
        constructor <;> intro h <;> omega
    have hodd_def : (∅ : Set ℤ).Definable addOrderLang Xodd := by
      have : Xodd = Xevenᶜ := by
        ext x
        simp only [Xodd, Xeven, Set.mem_compl_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨k, hk⟩ ⟨m, hm⟩; omega
        · intro h
          refine ⟨x 0 / 2, ?_⟩
          have hmod : x 0 % 2 = 0 ∨ x 0 % 2 = 1 := by omega
          rcases hmod with h0 | h1
          · exact absurd ⟨x 0 / 2, by omega⟩ h
          · omega
      rw [this]
      exact heven_def.compl
    have hP_fp : IsFinitePartition ({Xeven, Xodd} : Set (Set (Fin 1 → ℤ))) f.Dom := by
      rw [isFinitePartition_iff]
      refine ⟨(Set.finite_singleton Xodd).insert Xeven, ?_, ?_, ?_⟩
      · rintro X (rfl | rfl)
        · exact ⟨fun _ ↦ 2, ⟨1, by simp⟩⟩
        · exact ⟨fun _ ↦ 3, ⟨1, by simp⟩⟩
      · intro X hX Y hY hne
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
        · exact absurd rfl hne
        · simp only [Function.onFun, id_eq, Set.disjoint_left]
          rintro x ⟨k, hk⟩ ⟨m, hm⟩; omega
        · simp only [Function.onFun, id_eq, Set.disjoint_left]
          rintro x ⟨k, hk⟩ ⟨m, hm⟩; omega
        · exact absurd rfl hne
      · ext x
        simp only [Set.mem_sUnion, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
          exists_eq_left, Xeven, Xodd, Set.mem_ofPred_eq, f, PFun.lift, PFun.mem_dom,
          Part.mem_some_iff, exists_eq, iff_true]
        have hmod : x 0 % 2 = 0 ∨ x 0 % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · left; exact ⟨x 0 / 2, by omega⟩
        · right; exact ⟨x 0 / 2, by omega⟩
    have hP_dp : IsDefinablePartition addOrderLang {Xeven, Xodd} f.Dom :=
      isDefinablePartition_iff.mpr ⟨hP_fp, by rintro X (rfl | rfl); exacts [heven_def, hodd_def]⟩
    refine ⟨{Xeven, Xodd}, hP_dp, fun X hX ↦ ?_⟩
    rw [isIntQLinear_restrict_iff]
    rcases hX with rfl | rfl
    · refine ⟨Matrix.of fun _ _ ↦ (1 : ℚ) / 2, 0, fun a ⟨k, hk⟩ y hy ↦ ?_⟩
      simp only [f, PFun.lift, Part.mem_some_iff] at hy
      subst hy
      ext j
      have hdiv : a 0 / 2 = k := by omega
      simp only [intVecToRat_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
        Pi.zero_apply, add_zero, Fin.sum_univ_one]
      rw [hdiv, hk]
      push_cast; ring
    · refine ⟨Matrix.of fun _ _ ↦ (1 : ℚ) / 2, fun _ ↦ -(1 : ℚ) / 2, fun a ⟨k, hk⟩ y hy ↦ ?_⟩
      simp only [f, PFun.lift, Part.mem_some_iff] at hy
      subst hy
      ext j
      have hdiv : a 0 / 2 = k := by omega
      simp only [intVecToRat_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
        Fin.sum_univ_one]
      rw [hdiv, hk]
      push_cast; ring
  exact ⟨(thm_integer f).mpr hpw, hpw⟩

/-- Non-degenerate 2D polinear witness: the set `C + (1, -2) + ⟨(2, 1), (0, 3)⟩_*` where
`C = {(c₀, c₁) ∈ [0, 1)^2 | c₀ + c₁ < 1}` is polinear, semi-polinear, and mixed-definable. -/
theorem witness_polinear_2d :
    let C : Set (Fin 2 → ℝ) := unitCube 2 ∩ { c | c 0 + c 1 < 1 }
    let b : Fin 2 → ℤ := ![1, -2]
    let M : AddSubmonoid (Fin 2 → ℤ) := AddSubmonoid.closure ({![2, 1], ![0, 3]} : Set (Fin 2 → ℤ))
    let L : Set (Fin 2 → ℝ) := { s | ∃ c ∈ C, ∃ m ∈ M, s = c + intVecToReal (b + m) }
    IsPolinear L ∧ IsMixedDefinable L := by
  intro C b M L
  have hpol : IsPolinear L := by
    rw [isPolinear_iff]
    have hCpoly : IsPolyhedralConvex C := by
      refine (IsPolyhedralConvex.unitCube 2).inter ?_
      rw [isPolyhedralConvex_iff]
      refine ⟨[⟨fun _ ↦ 1, .lt, 1⟩], ?_⟩
      ext c
      simp [mem_polyhedralSolutionSet_iff, LinConstraint.holds_iff, Fin.sum_univ_two]
    have hCne : C.Nonempty := by
      refine ⟨![(1 : ℝ) / 4, 1 / 2], ?_, by norm_num⟩
      rw [mem_unitCube_iff]
      intro i; fin_cases i <;> norm_num
    have hMfg : M.FG :=
      AddSubmonoid.isAddFG_iff_finite.mpr ⟨{![2, 1], ![0, 3]}, Set.toFinite _, rfl⟩
    exact ⟨C, b, M, hCpoly, Set.inter_subset_left, hCne, hMfg, rfl⟩
  exact ⟨hpol, thm_mixed_sets.mpr hpol.isSemiPolinear⟩

/-- Non-degenerate mixed-definable function witness: `f(x) = 2 * {x} + 3 * ⌊x⌋ + 1/2` on `ℝ^1`
has distinct fractional and integer slopes and satisfies `IsSimple`, `IsMixedLinear`,
`IsPiecewiseSimple`, and `IsMixedDefinableFun`. -/
theorem witness_mixed_affine_floor_fract :
    let f : (Fin 1 → ℝ) →. (Fin 1 → ℝ) :=
      PFun.lift fun x _ ↦ 2 * Int.fract (x 0) + 3 * (⌊x 0⌋ : ℝ) + 1 / 2
    IsSimple f ∧ IsMixedLinear f ∧ IsPiecewiseSimple f ∧ IsMixedDefinableFun f := by
  intro f
  have hsimp : IsSimple f := by
    rw [isSimple_iff]
    refine ⟨by simpa [f] using IsSemiPolinear.univ 1, fun _ ↦ (1 : ℚ) / 2,
      Matrix.of fun _ _ ↦ 2, Matrix.of fun _ _ ↦ 3, fun c z hc _ ↦ ?_⟩
    have huniq := unique_fract_floor_decomp hc (z := z)
    have hfr0 : Int.fract ((c + intVecToReal z) 0) = c 0 := by
      simpa [vecFract_apply] using congr_fun huniq.1 0
    have hfl0 : ⌊(c + intVecToReal z) 0⌋ = z 0 := by
      simpa [vecFloor_apply] using congr_fun huniq.2 0
    simp only [f, PFun.lift, Part.mem_some_iff]
    ext j
    rw [hfr0, hfl0]
    simp only [Pi.add_apply, ratVecToReal_apply, Matrix.mulVec, dotProduct, ratMatToReal_apply,
      Matrix.of_apply, intVecToReal_apply, Fin.sum_univ_one]
    push_cast
    ring
  have hml : IsMixedLinear f := hsimp.isMixedLinear
  have hpw : IsPiecewiseSimple f := by
    rw [isPiecewiseSimple_iff]
    have hfp : IsFinitePartition ({f.Dom} : Set (Set (Fin 1 → ℝ))) f.Dom := by
      rw [isFinitePartition_iff]
      refine ⟨Set.finite_singleton _, ?_, Set.pairwiseDisjoint_singleton _ _,
        Set.sUnion_singleton _⟩
      rintro X rfl
      exact ⟨0, by simp [f]⟩
    refine ⟨{f.Dom}, hfp, fun X hX ↦ ?_⟩
    rcases Set.mem_singleton_iff.mp hX with rfl
    have heq : f.restrict (hfp.subset_of_mem hX) = f := by
      ext x y
      simp only [PFun.mem_restrict, and_iff_right_iff_imp]
      intro hy; exact (PFun.mem_dom f x).mpr ⟨y, hy⟩
    rwa [heq]
  exact ⟨hsimp, hml, hpw, (thm_mixed_functions f).mpr hpw⟩

end Papers.arxiv_2607_05701
