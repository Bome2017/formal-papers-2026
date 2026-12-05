module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo Csirmaz, "On the Supremum of
   Singleton Ratios in Submodular Functions", arXiv:2604.23634,
   https://arxiv.org/abs/2604.23634. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23634.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.InformationTheory.Entropy.Polymatroid
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Lower Bound on `λ_n` via Extremal-Margin Entropic Polymatroids

Formalizes the lower bound of László Csirmaz, *"On the Supremum of Singleton Ratios in
Submodular Functions"* (`sdsf.tex`, `arXiv:2604.23634`),
establishing `(n : ℝ) / (2 * Real.logb 2 n) ≤ lambdaRatio n` for every `n ≥ 2`:

* `HasExtremalMargins`, `hasExtremalMargins_of_decomp` (Property (a)),
  `condMut_ge_of_hasExtremalMargins` (Lemma 3), and `singletonRatio_ge_of_hasExtremalMargins`
  (Property (b)).
* `exists_polymatroid_hasExtremalMargins` (Property (c)) and
  `two_pow_sub_one_div_le_lambdaRatio` via `ZMod 2`-linear entropic polymatroids on
  `1 + k + 2 ^ k` elements, together with `two_le_lambdaRatio_four` (`n = 4` witness).
* `div_two_mul_logb_le_lambdaRatio` (`Theorem 1`) for all `n ≥ 2`.

## Source correspondence (`sdsf.tex`)

* Conditions `(i)`–`(ii)` (`sdsf.tex:358-381`): `HasExtremalMargins`, `hasExtremalMargins_def`,
  `hasExtremalMargins_iff`.
* Property `(a)` (`sdsf.tex:346-347, 383-387`): `hasExtremalMargins_of_decomp`.
* Lemma 3 (`sdsf.tex:389-403`): `condMut_ge_of_hasExtremalMargins`.
* Property `(b)` (`sdsf.tex:348-349, 404-422`): `singletonRatio_ge_of_hasExtremalMargins`.
* Property `(c)` (`sdsf.tex:350, 423-478`): `exists_polymatroid_hasExtremalMargins`,
  `two_pow_sub_one_div_le_lambdaRatio`.
* Main lower bound (`sdsf.tex:279-281`): `div_two_mul_logb_le_lambdaRatio`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_23634

open scoped ENNReal
open MeasureTheory PaperLib.Optimization.Combinatorial

/-! ### 1. Extremal-margin conditions `(i)`–`(ii)`, Lemma 3, and Properties `(a)`–`(b)` -/

section ExtremalMargins

variable {N : Type*}

/-- Extremal marginal-gain conditions `(i)` and `(ii)` for `f : Finset N → ℝ` with respect to
`a : N`, subsets `Xseq : Fin m → Finset N`, and elements `y : Fin m → N`:
`(i)` `f(a ∣ X_i ∪ {y_i}) = 0` (`i : Fin m`), and
`(ii)` `f(a ∣ X_i ∪ {y_0, ..., y_{i - 1}}) = f {a}` (`1 ≤ i < m`). -/
def HasExtremalMargins [DecidableEq N] {m : ℕ} (a : N) (Xseq : Fin m → Finset N)
    (y : Fin m → N) (f : Finset N → ℝ) : Prop :=
  (∀ i : Fin m, setCond f {a} (insert (y i) (Xseq i)) = 0) ∧
  (∀ i : ℕ, 1 ≤ i → ∀ him : i < m,
    setCond f {a} (Xseq ⟨i, him⟩ ∪ Finset.image y (Finset.Iio ⟨i, him⟩)) = f {a})

/-- Definitional formula for `HasExtremalMargins`. -/
theorem hasExtremalMargins_def [DecidableEq N] {m : ℕ} (a : N) (Xseq : Fin m → Finset N)
    (y : Fin m → N) (f : Finset N → ℝ) :
    HasExtremalMargins a Xseq y f =
      ((∀ i : Fin m, setCond f {a} (insert (y i) (Xseq i)) = 0) ∧
      (∀ i : ℕ, 1 ≤ i → ∀ him : i < m,
        setCond f {a} (Xseq ⟨i, him⟩ ∪ Finset.image y (Finset.Iio ⟨i, him⟩)) = f {a})) := by
  simp only [HasExtremalMargins]

/-- Characterization of `HasExtremalMargins`. -/
@[simp, grind =] theorem hasExtremalMargins_iff [DecidableEq N] {m : ℕ} (a : N)
    (Xseq : Fin m → Finset N) (y : Fin m → N) (f : Finset N → ℝ) :
    HasExtremalMargins a Xseq y f ↔
      (∀ i : Fin m, setCond f {a} (insert (y i) (Xseq i)) = 0) ∧
      (∀ i : ℕ, 1 ≤ i → ∀ him : i < m,
        setCond f {a} (Xseq ⟨i, him⟩ ∪ Finset.image y (Finset.Iio ⟨i, him⟩)) = f {a}) := by
  simp only [HasExtremalMargins]

private lemma setCond_add [DecidableEq N] (g h : Finset N → ℝ) (A B : Finset N) :
    setCond (fun S ↦ g S + h S) A B = setCond g A B + setCond h A B := by
  simp only [setCond_apply]; ring

/-- **Property (a)**: if `f = g + h` is a decomposition into polymatroid rank functions and `f`
satisfies `HasExtremalMargins`, then `g` also satisfies `HasExtremalMargins`. -/
theorem hasExtremalMargins_of_decomp [DecidableEq N] {m : ℕ} {a : N}
    {Xseq : Fin m → Finset N} {y : Fin m → N} {f g h : Finset N → ℝ}
    (hg : IsPolymatroidFn g) (hh : IsPolymatroidFn h)
    (hsum : ∀ S : Finset N, f S = g S + h S) (hM : HasExtremalMargins a Xseq y f) :
    HasExtremalMargins a Xseq y g := by
  have hf_eq : f = fun S ↦ g S + h S := funext hsum
  rw [hasExtremalMargins_iff] at hM ⊢
  refine ⟨fun i ↦ ?_, fun i hi him ↦ ?_⟩
  · have h0 := hM.1 i; rw [hf_eq, setCond_add] at h0
    linarith [hg.setCond_nonneg {a} (insert (y i) (Xseq i)),
      hh.setCond_nonneg {a} (insert (y i) (Xseq i))]
  · have h1 := hM.2 i hi him; rw [hf_eq, setCond_add] at h1
    set A := Xseq ⟨i, him⟩ ∪ Finset.image y (Finset.Iio ⟨i, him⟩)
    linarith [hg.setCond_le_self {a} A, hh.setCond_le_self {a} A]

private lemma setCond_eq_zero_of_subset [DecidableEq N] {f : Finset N → ℝ}
    (hf : IsPolymatroidFn f) {a : N} {A B : Finset N} (hAB : A ⊆ B)
    (hA0 : setCond f {a} A = 0) : f (insert a B) = f B := by
  have h0 : setCond f {a} B = 0 :=
    le_antisymm ((hf.setCond_anti_right {a} hAB).trans_eq hA0) (hf.setCond_nonneg {a} B)
  rwa [setCond_apply, Finset.singleton_union, sub_eq_zero] at h0

/-- Under `HasExtremalMargins` for a polymatroid rank function `f` with `Xseq 0 = X`
and `Xseq i ⊆ X`, every index `1 ≤ i < m` satisfies
`f {a} ≤ setCondMut f X {y ⟨i, him⟩} (Finset.image y (Finset.Iio ⟨i, him⟩))`. -/
theorem condMut_ge_of_hasExtremalMargins [DecidableEq N] {m : ℕ} {a : N} {X : Finset N}
    {Xseq : Fin m → Finset N} {y : Fin m → N} {f : Finset N → ℝ}
    (hf : IsPolymatroidFn f) (hm : 0 < m) (hX0 : Xseq ⟨0, hm⟩ = X)
    (hXsub : ∀ i : Fin m, Xseq i ⊆ X) (hM : HasExtremalMargins a Xseq y f)
    {i : ℕ} (hi : 1 ≤ i) (him : i < m) :
    f {a} ≤ setCondMut f X {y ⟨i, him⟩} (Finset.image y (Finset.Iio ⟨i, him⟩)) := by
  rw [hasExtremalMargins_iff] at hM
  let idx : Fin m := ⟨i, him⟩; let idx0 : Fin m := ⟨0, hm⟩
  let Yprev : Finset N := Finset.image y (Finset.Iio idx)
  let C : Finset N := Xseq idx ∪ Yprev
  have hchain : setCondMut f X {y idx} Yprev =
      setCondMut f X {y idx} C + setCondMut f (Xseq idx) {y idx} Yprev := by
    dsimp only [C]; conv_lhs =>
      rw [setCondMut_comm, ← Finset.union_eq_left.mpr (hXsub idx), setCondMut_chain_right,
        setCondMut_comm (f := f) {y idx} X, setCondMut_comm (f := f) {y idx} (Xseq idx)]
  have hy0_mem : y idx0 ∈ Yprev :=
    Finset.mem_image_of_mem y (Finset.mem_Iio.mpr (show (0 : ℕ) < i by omega))
  have hX_y0_sub : insert (y idx0) (Xseq idx0) ⊆ X ∪ C := by
    rw [hX0]
    exact Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_union_right _ hy0_mem), Finset.subset_union_left⟩
  have hXC : f (insert a (X ∪ C)) = f (X ∪ C) :=
    setCond_eq_zero_of_subset hf hX_y0_sub (hM.1 idx0)
  have hXyC : f (insert a (X ∪ {y idx} ∪ C)) = f (X ∪ {y idx} ∪ C) :=
    setCond_eq_zero_of_subset hf
      (hX_y0_sub.trans (Finset.union_subset_union_left Finset.subset_union_left)) (hM.1 idx0)
  have hyC : f (insert a ({y idx} ∪ C)) = f ({y idx} ∪ C) := setCond_eq_zero_of_subset hf
    (Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ (Finset.mem_singleton_self _),
      fun _ h ↦ Finset.mem_union_right _ (Finset.mem_union_left _ h)⟩) (hM.1 idx)
  have hC : f (insert a C) = f C + f {a} := by
    have h := hM.2 i hi him; rw [setCond_apply, Finset.singleton_union] at h; linarith
  have hshift : setCondMut f X {y idx} C = setCondMut f X {y idx} (insert a C) + f {a} := by
    simp only [setCondMut_apply, Finset.union_insert]; rw [hXC, hyC, hXyC, hC]; ring
  linarith [hf.setCondMut_nonneg (Xseq idx) {y idx} Yprev,
    hf.setCondMut_nonneg X {y idx} (insert a C)]

/-- **Property (b)**: under `HasExtremalMargins` for a polymatroid rank function `f` with
`0 < f {a}`, `1 ≤ m`, `Xseq 0 = X`, `Xseq i ⊆ X`, and `1 ≤ X.card`, the singleton ratio
satisfies `((m - 1 : ℕ) : ℝ) / (X.card : ℝ) ≤ singletonRatio f a`. -/
theorem singletonRatio_ge_of_hasExtremalMargins [Fintype N] [DecidableEq N] {m : ℕ} {a : N}
    {X : Finset N} {Xseq : Fin m → Finset N} {y : Fin m → N} {f : Finset N → ℝ}
    (hf : IsPolymatroidFn f) (hm : 1 ≤ m) (hX0 : Xseq ⟨0, hm⟩ = X)
    (hXsub : ∀ i : Fin m, Xseq i ⊆ X) (hM : HasExtremalMargins a Xseq y f)
    (ha : 0 < f {a}) (hXcard : 1 ≤ X.card) :
    ((m - 1 : ℕ) : ℝ) / (X.card : ℝ) ≤ singletonRatio f a := by
  let y0 : N := y ⟨0, hm⟩
  let Yp : ℕ → Finset N := fun k ↦ (Finset.univ.filter (fun j : Fin m ↦ j.1 < k)).image y
  have hprefix : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      ((k - 1 : ℕ) : ℝ) * f {a} ≤ setCondMut f X (Yp k) {y0} := by
    intro k hk1 hkm
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk1 with h1 | hk_gt
      · have hk0 : k = 0 := by omega
        subst hk0
        have hfilt : Finset.univ.filter (fun j : Fin m ↦ j.1 < 1) = {⟨0, hm⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        have hY1 : Yp 1 = {y0} := by
          rw [show Yp 1 = (Finset.univ.filter (fun j : Fin m ↦ j.1 < 1)).image y from rfl,
            hfilt, Finset.image_singleton]
        simp [hY1, setCondMut_apply]
      · have hk_ge1 : 1 ≤ k := by omega
        have hk_lt : k < m := by omega
        have hfilt : Finset.univ.filter (fun j : Fin m ↦ j.1 < k + 1) =
            insert ⟨k, hk_lt⟩ (Finset.univ.filter (fun j : Fin m ↦ j.1 < k)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hYsucc : Yp (k + 1) = insert (y ⟨k, hk_lt⟩) (Yp k) := by
          rw [show Yp (k + 1) = (Finset.univ.filter (fun j : Fin m ↦ j.1 < k + 1)).image y
            from rfl, hfilt, Finset.image_insert]
        have hy0_mem : y0 ∈ Yp k :=
          Finset.mem_image_of_mem y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_ge1⟩)
        have hY_eq : Yp k = Finset.image y (Finset.Iio ⟨k, hk_lt⟩) := by
          ext z; simp [Yp, Fin.lt_def]
        have hstep := condMut_ge_of_hasExtremalMargins hf (by omega) hX0 hXsub hM hk_ge1 hk_lt
        rw [← hY_eq] at hstep
        have hchain : setCondMut f X (Yp (k + 1)) {y0} =
            setCondMut f X {y ⟨k, hk_lt⟩} (Yp k) + setCondMut f X (Yp k) {y0} := by
          rw [hYsucc, setCondMut_chain_singleton,
            Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hy0_mem)]
        have hcast : ((k + 1 - 1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
          rw [show k + 1 - 1 = k - 1 + 1 by omega, Nat.cast_add, Nat.cast_one]
        rw [hcast, add_mul, one_mul, hchain]; linarith [ih hk_ge1 hk_lt.le]
  have hmut_le_cond : setCondMut f X (Yp m) {y0} ≤ setCond f X {y0} := by
    have hdiff : setCondMut f X (Yp m) {y0} = setCond f X {y0} - setCond f X (Yp m ∪ {y0}) := by
      simp only [setCondMut_apply, setCond_apply, Finset.union_assoc]; ring
    linarith [hf.setCond_nonneg X (Yp m ∪ {y0})]
  have hfX_le : f X ≤ (X.card : ℝ) * singletonRatio f a * f {a} := by
    calc f X ≤ ∑ b ∈ X, f {b} := hf.le_sum_singleton X
      _ ≤ ∑ _b ∈ X, singletonRatio f a * f {a} :=
            Finset.sum_le_sum fun b _ ↦ (div_le_iff₀ ha).mp (div_le_singletonRatio f a b)
      _ = (X.card : ℝ) * singletonRatio f a * f {a} := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hcomb : ((m - 1 : ℕ) : ℝ) * f {a} ≤ ((X.card : ℝ) * singletonRatio f a) * f {a} := by
    linarith [hprefix m hm le_rfl, hf.setCond_le_self X {y0}]
  exact (div_le_iff₀' (Nat.cast_pos.mpr (by omega))).mpr (le_of_mul_le_mul_right hcomb ha)

end ExtremalMargins

/-! ### 2. Uniform `AddMonoidHom` Shannon entropy and `k`-construction (`Property (c)`) -/

section EntropicConstruction

private lemma card_range_mul_card_ker {Ω H : Type*} [AddCommGroup Ω]
    [AddCommGroup H] (L : Ω →+ H) :
    Nat.card L.range * Nat.card L.ker = Nat.card Ω := by
  classical
  let s : L.range → Ω := fun y ↦ Classical.choose y.2
  have hs : ∀ y : L.range, L (s y) = y.1 := fun y ↦ Classical.choose_spec y.2
  let e : L.range × L.ker ≃ Ω :=
    { toFun := fun p ↦ s p.1 + p.2.1
      invFun := fun ω ↦
        (L.rangeRestrict ω, ⟨ω - s (L.rangeRestrict ω), by simp [AddMonoidHom.mem_ker, hs]⟩)
      left_inv := fun ⟨y, z⟩ ↦ by
        have hrr : L.rangeRestrict (s y + z.1) = y := Subtype.ext <|
          show L (s y + z.1) = y.1 by rw [map_add, hs, AddMonoidHom.mem_ker.mp z.2, add_zero]
        exact Prod.ext hrr (Subtype.ext (by simp [hrr]))
      right_inv := fun ω ↦ add_sub_cancel _ _ }
  rw [← Nat.card_prod]; exact Nat.card_congr e

private lemma uniformFintype_map_rangeRestrict {Ω H : Type*} [Fintype Ω] [AddCommGroup Ω]
    [AddCommGroup H] (L : Ω →+ H) [Fintype L.range] :
    (PMF.uniformFintype Ω).map L.rangeRestrict = PMF.uniformFintype L.range := by
  classical
  have _ : Nonempty L.range := ⟨0⟩; have _ : Nonempty L.ker := ⟨0⟩
  ext y
  rw [PMF.map_apply, tsum_fintype]; simp only [PMF.uniformFintype_apply]
  obtain ⟨ω₀, hω₀⟩ := y.2
  let s : Finset Ω := Finset.univ.filter (fun a : Ω ↦ y = L.rangeRestrict a)
  let e : ↥s ≃ L.ker :=
    { toFun := fun a ↦ ⟨a.1 - ω₀, by
        have hLa : L a.1 = y.1 := congrArg Subtype.val ((Finset.mem_filter.mp a.2).2.symm)
        rw [AddMonoidHom.mem_ker, map_sub, hLa, hω₀, sub_self]⟩
      invFun := fun z ↦ ⟨ω₀ + z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (by
        change y.1 = L (ω₀ + z.1); rw [map_add, hω₀, AddMonoidHom.mem_ker.mp z.2, add_zero])⟩⟩
      left_inv := fun a ↦ Subtype.ext (add_sub_cancel ω₀ a.1)
      right_inv := fun z ↦ Subtype.ext (add_sub_cancel_left ω₀ z.1) }
  have hs_card : s.card = Nat.card L.ker := by
    rw [← Fintype.card_coe, Fintype.card_congr e, Nat.card_eq_fintype_card]
  have hcard_eq : Fintype.card Ω = Fintype.card L.range * Nat.card L.ker := by
    have hc := card_range_mul_card_ker L
    rw [Nat.card_eq_fintype_card (α := L.range), Nat.card_eq_fintype_card (α := Ω)] at hc
    exact hc.symm
  have hker_ne0 : (Nat.card L.ker : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hker_top : (Nat.card L.ker : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hsum : (∑ a : Ω, if y = L.rangeRestrict a then (Fintype.card Ω : ℝ≥0∞)⁻¹ else 0) =
      (s.card : ℝ≥0∞) * (Fintype.card Ω : ℝ≥0∞)⁻¹ := by simp [s, Finset.sum_ite]
  trans (s.card : ℝ≥0∞) * (Fintype.card Ω : ℝ≥0∞)⁻¹
  · convert hsum
  rw [hs_card, hcard_eq, Nat.cast_mul, mul_comm (Fintype.card L.range : ℝ≥0∞),
    ENNReal.mul_inv (Or.inl hker_ne0) (Or.inl hker_top), ← mul_assoc,
    ENNReal.mul_inv_cancel hker_ne0 hker_top, one_mul]

private lemma shannonEntropyRVReal_uniform_addMonoidHom {Ω H : Type*} [Fintype Ω] [AddCommGroup Ω]
    [Fintype H] [AddCommGroup H] [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSingletonClass H] (L : Ω →+ H) (hL : Measurable L) :
    InformationTheory.shannonEntropyRVReal L (PMF.uniformFintype Ω).toMeasure =
      Real.log (Nat.card L.range) := by
  classical
  have _ : Nonempty L.range := ⟨0⟩
  let q : PMF L.range := (PMF.uniformFintype Ω).map L.rangeRestrict
  have hcomp : (PMF.uniformFintype Ω).map L = q.map Subtype.val := by
    dsimp only [q]; rw [PMF.map_comp]; rfl
  rw [InformationTheory.shannonEntropyRVReal_def, PMF.toMeasure_map L (PMF.uniformFintype Ω) hL,
    InformationTheory.shannonEntropyReal_toMeasure, hcomp,
    InformationTheory.pmfShannonEntropyReal_map_of_injective q Subtype.val_injective]
  dsimp only [q]
  rw [uniformFintype_map_rangeRestrict L,
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl,
    Nat.card_eq_fintype_card]

private lemma card_range_eq_mul_of_card_ker {Ω H₁ H₂ : Type*} [Finite Ω] [AddCommGroup Ω]
    [AddCommGroup H₁] [AddCommGroup H₂] (L₁ : Ω →+ H₁) (L₂ : Ω →+ H₂) (c : ℕ)
    (hker : Nat.card L₁.ker = c * Nat.card L₂.ker) :
    Nat.card L₂.range = c * Nat.card L₁.range := by
  have _ : Nonempty L₂.ker := ⟨0⟩
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos <| calc
    Nat.card L₂.range * Nat.card L₂.ker = Nat.card Ω := card_range_mul_card_ker L₂
    _ = Nat.card L₁.range * Nat.card L₁.ker := (card_range_mul_card_ker L₁).symm
    _ = (c * Nat.card L₁.range) * Nat.card L₂.ker := by rw [hker]; ring

private lemma card_range_addMonoidHom_eq_two_mul {Ω I W : Type*} [Finite Ω] [AddCommGroup Ω]
    [DecidableEq I] [AddCommGroup W] (U : I → (Ω →+ W)) (a : I) (S : Finset I)
    (e : Ω →+ ZMod 2) (hker : (U a).ker = e.ker)
    (hv₀ : ∃ v₀ : Ω, (∀ i ∈ S, U i v₀ = 0) ∧ e v₀ ≠ 0) :
    Nat.card (AddMonoidHom.pi (fun i : ↥(insert a S) ↦ U i.1)).range =
      2 * Nat.card (AddMonoidHom.pi (fun i : ↥S ↦ U i.1)).range := by
  classical
  let L₁ : Ω →+ (↥S → W) := AddMonoidHom.pi (fun i ↦ U i.1)
  let L₂ : Ω →+ (↥(insert a S) → W) := AddMonoidHom.pi (fun i ↦ U i.1)
  let φ : L₁.ker →+ ZMod 2 := e.comp L₁.ker.subtype
  obtain ⟨v₀, hv₀S, hv₀e⟩ := hv₀
  have hv₀_ker : v₀ ∈ L₁.ker := AddMonoidHom.mem_ker.mpr (funext fun ⟨i, hi⟩ ↦ hv₀S i hi)
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hφ_surj : Function.Surjective φ := fun c ↦ by
    rcases hz2 c with rfl | rfl
    exacts [⟨0, map_zero φ⟩, ⟨⟨v₀, hv₀_ker⟩, (hz2 (e v₀)).resolve_left hv₀e⟩]
  have hφ_card : Nat.card φ.range = 2 := by
    let eR : φ.range ≃ ZMod 2 := ⟨fun y ↦ y.1, fun c ↦ ⟨c, hφ_surj c⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr eR, Nat.card_eq_fintype_card, ZMod.card]
  have hker_equiv : φ.ker ≃ L₂.ker :=
    { toFun := fun z ↦ ⟨z.1.1, AddMonoidHom.mem_ker.mpr <| funext fun ⟨i, hi⟩ ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hiS
        · exact AddMonoidHom.mem_ker.mp (hker ▸ AddMonoidHom.mem_ker.mpr
            (AddMonoidHom.mem_ker.mp z.2))
        · exact congrFun (AddMonoidHom.mem_ker.mp z.1.2) ⟨i, hiS⟩⟩
      invFun := fun w ↦ ⟨⟨w.1, AddMonoidHom.mem_ker.mpr <| funext fun ⟨i, hiS⟩ ↦
        congrFun (AddMonoidHom.mem_ker.mp w.2) ⟨i, Finset.mem_insert_of_mem hiS⟩⟩, by
          rw [AddMonoidHom.mem_ker]
          have hw : w.1 ∈ (U a).ker := AddMonoidHom.mem_ker.mpr
            (congrFun (AddMonoidHom.mem_ker.mp w.2) ⟨a, Finset.mem_insert_self a S⟩)
          exact (AddMonoidHom.mem_ker.mp (hker ▸ hw) : e w.1 = 0)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine card_range_eq_mul_of_card_ker L₁ L₂ 2 ?_
  have hc := card_range_mul_card_ker φ
  rw [hφ_card, Nat.card_congr hker_equiv] at hc; exact hc.symm

private lemma card_range_singleton_eq_two {Ω I W : Type*} [Finite Ω] [AddCommGroup Ω]
    [AddCommGroup W] (U : I → (Ω →+ W)) (a : I)
    (e : Ω →+ ZMod 2) (hker : (U a).ker = e.ker) (hv₀ : ∃ v₀ : Ω, e v₀ ≠ 0) :
    Nat.card (AddMonoidHom.pi (fun i : ↥({a} : Finset I) ↦ U i.1)).range = 2 := by
  classical
  have _ : Subsingleton (↥(∅ : Finset I) → W) :=
    ⟨fun _ _ ↦ funext fun i ↦ False.elim (Finset.notMem_empty _ i.2)⟩
  obtain ⟨v₀, hv₀⟩ := hv₀
  rw [show ({a} : Finset I) = insert a ∅ from rfl, card_range_addMonoidHom_eq_two_mul U a ∅ e hker
    ⟨v₀, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi), hv₀⟩, Nat.card_unique, mul_one]

private lemma card_range_insert_eq_of_ker_le {Ω I W : Type*} [Finite Ω] [AddCommGroup Ω]
    [DecidableEq I] [AddCommGroup W] (U : I → (Ω →+ W)) (a : I) (S : Finset I)
    (hle : ∀ ω : Ω, (∀ i ∈ S, U i ω = 0) → U a ω = 0) :
    Nat.card (AddMonoidHom.pi (fun i : ↥(insert a S) ↦ U i.1)).range =
      Nat.card (AddMonoidHom.pi (fun i : ↥S ↦ U i.1)).range := by
  classical
  let L₁ : Ω →+ (↥S → W) := AddMonoidHom.pi (fun i ↦ U i.1)
  let L₂ : Ω →+ (↥(insert a S) → W) := AddMonoidHom.pi (fun i ↦ U i.1)
  have hker_equiv : L₂.ker ≃ L₁.ker :=
    { toFun := fun w ↦ ⟨w.1, AddMonoidHom.mem_ker.mpr <| funext fun ⟨i, hiS⟩ ↦
        congrFun (AddMonoidHom.mem_ker.mp w.2) ⟨i, Finset.mem_insert_of_mem hiS⟩⟩
      invFun := fun z ↦ ⟨z.1, AddMonoidHom.mem_ker.mpr <| funext fun ⟨i, hi⟩ ↦ by
        have hzS : ∀ j ∈ S, U j z.1 = 0 :=
          fun j hj ↦ congrFun (AddMonoidHom.mem_ker.mp z.2) ⟨j, hj⟩
        rcases Finset.mem_insert.mp hi with rfl | hiS
        exacts [hle z.1 hzS, hzS i hiS]⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  simpa only [one_mul] using
    card_range_eq_mul_of_card_ker L₁ L₂ 1 (by rw [one_mul, Nat.card_congr hker_equiv])

private lemma isPolymatroidFn_log2_entropy {Ω I W : Type*} [Fintype Ω] [AddCommGroup Ω]
    [DecidableEq I] [Fintype W] [AddCommGroup W] (U : I → (Ω →+ W)) :
    let _ : MeasurableSpace Ω := ⊤
    let _ : MeasurableSpace W := ⊤
    let P : Measure Ω := (PMF.uniformFintype Ω).toMeasure
    let f : Finset I → ℝ := fun S ↦
      InformationTheory.subsetEntropyRVReal (fun i ω ↦ U i ω) P S / Real.log 2
    IsPolymatroidFn f ∧
      ∀ S : Finset I,
        f S = Real.log (Nat.card (AddMonoidHom.pi (fun i : ↥S ↦ U i.1)).range) / Real.log 2 := by
  classical
  let _ : MeasurableSpace Ω := ⊤; let _ : MeasurableSpace W := ⊤
  have _ : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass W := ⟨fun _ ↦ trivial⟩
  let P : Measure Ω := (PMF.uniformFintype Ω).toMeasure
  have hrank := InformationTheory.isPolymatroidRank_subsetEntropyRVReal
    (P := P) (U := fun i ω ↦ U i ω) (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have hpoly0 : IsPolymatroidFn (InformationTheory.subsetEntropyRVReal (fun i ω ↦ U i ω) P) :=
    ⟨hrank.map_empty, hrank.mono, (TauCeti.isSubmodular_def _).mpr hrank.submodular⟩
  have hpoly : IsPolymatroidFn
      (fun S ↦ InformationTheory.subsetEntropyRVReal (fun i ω ↦ U i ω) P S / Real.log 2) := by
    simpa only [div_eq_mul_inv, mul_comm, smul_eq_mul] using
      hpoly0.smul (inv_nonneg.mpr (Real.log_pos (by norm_num)).le)
  refine ⟨hpoly, fun S ↦ ?_⟩
  dsimp only; rw [InformationTheory.subsetEntropyRVReal_eq_shannonEntropyRVReal]
  change InformationTheory.shannonEntropyRVReal (AddMonoidHom.pi (fun i : ↥S ↦ U i.1))
      (PMF.uniformFintype Ω).toMeasure / Real.log 2 = _
  rw [shannonEntropyRVReal_uniform_addMonoidHom (AddMonoidHom.pi fun i : ↥S ↦ U i.1)
    Measurable.of_discrete]

private lemma sum_two_pow_lt (k : ℕ) (S : Finset (Fin k)) : ∑ j ∈ S, 2 ^ j.1 < 2 ^ k := by
  have hle : ∑ j ∈ S, 2 ^ j.1 ≤ ∑ j : Fin k, 2 ^ j.1 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have htot : ∀ n : ℕ, ∑ j : Fin n, 2 ^ j.1 + 1 = 2 ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; omega
  have := htot k; omega

private lemma sum_two_pow_inj (k : ℕ) :
    Function.Injective (fun S : Finset (Fin k) ↦ ∑ j ∈ S, 2 ^ j.1) := by
  induction k with
  | zero => intro S T _; exact Subsingleton.elim S T
  | succ k ih =>
    intro S T hST
    have hsplit : ∀ A : Finset (Fin (k + 1)), ∑ j ∈ A, 2 ^ j.1 =
        (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.castSucc ∈ A), 2 ^ j.1) +
          if Fin.last k ∈ A then 2 ^ k else 0 := fun A ↦ by
      nth_rw 1 [← Finset.inter_univ A, Finset.inter_comm, ← Finset.sum_ite_mem]
      rw [Fin.sum_univ_castSucc, Fin.val_last]
      congr 1; simp only [Fin.val_castSucc]; rw [← Finset.sum_filter]
    let S₀ := Finset.univ.filter (fun j : Fin k ↦ j.castSucc ∈ S)
    let T₀ := Finset.univ.filter (fun j : Fin k ↦ j.castSucc ∈ T)
    have hS0 : ∑ j ∈ S₀, 2 ^ j.1 < 2 ^ k := sum_two_pow_lt k S₀
    have hT0 : ∑ j ∈ T₀, 2 ^ j.1 < 2 ^ k := sum_two_pow_lt k T₀
    dsimp only at hST; rw [hsplit S, hsplit T] at hST
    change ∑ j ∈ S₀, 2 ^ j.1 + (if Fin.last k ∈ S then 2 ^ k else 0) =
      ∑ j ∈ T₀, 2 ^ j.1 + (if Fin.last k ∈ T then 2 ^ k else 0) at hST
    have hpair : (Fin.last k ∈ S ↔ Fin.last k ∈ T) ∧ S₀ = T₀ := by
      by_cases hs : Fin.last k ∈ S <;> by_cases ht : Fin.last k ∈ T <;>
        simp only [hs, ht, ↓reduceIte] at hST
      · exact ⟨iff_of_true hs ht, ih (Nat.add_right_cancel hST)⟩
      · omega
      · omega
      · exact ⟨iff_of_false hs ht, ih (Nat.add_right_cancel hST)⟩
    ext j
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp j.isLt) with hj | hj
    · rw [show j = Fin.last k from Fin.ext hj]; exact hpair.1
    · have hmem : ∀ A : Finset (Fin (k + 1)),
          j ∈ A ↔ ⟨j.1, hj⟩ ∈ Finset.univ.filter (fun i : Fin k ↦ i.castSucc ∈ A) :=
        fun A ↦ by simp [Fin.castSucc_mk]
      rw [hmem S, hmem T]; change ⟨j.1, hj⟩ ∈ S₀ ↔ ⟨j.1, hj⟩ ∈ T₀; rw [hpair.2]

private noncomputable def maskEquiv (k : ℕ) : Finset (Fin k) ≃ Fin (2 ^ k) :=
  let toFin : Finset (Fin k) → Fin (2 ^ k) := fun S ↦ ⟨∑ j ∈ S, 2 ^ j.1, sum_two_pow_lt k S⟩
  Equiv.ofBijective toFin ((Fintype.bijective_iff_injective_and_card toFin).mpr
    ⟨fun _ _ h ↦ sum_two_pow_inj k (congrArg Fin.val h), by simp⟩)

/-- **Property (c)**: for every `k : ℕ`, there exists a polymatroid rank function `f` on
`1 + k + 2 ^ k` elements with `0 < f {a}` satisfying `HasExtremalMargins` for a descending
chain of `2 ^ k` subsets `X_0 = X, ..., X_{2 ^ k - 1} = ∅` of a `k`-element set `X`. -/
theorem exists_polymatroid_hasExtremalMargins (k : ℕ) :
    ∃ (a : Unit ⊕ Fin k ⊕ Fin (2 ^ k))
      (X : Finset (Unit ⊕ Fin k ⊕ Fin (2 ^ k)))
      (Xseq : Fin (2 ^ k) → Finset (Unit ⊕ Fin k ⊕ Fin (2 ^ k)))
      (y : Fin (2 ^ k) → (Unit ⊕ Fin k ⊕ Fin (2 ^ k)))
      (f : Finset (Unit ⊕ Fin k ⊕ Fin (2 ^ k)) → ℝ),
      X.card = k ∧ Xseq ⟨0, Nat.pow_pos (by norm_num)⟩ = X ∧ (∀ i, Xseq i ⊆ X) ∧
      (∀ i j, i < j → ¬(Xseq i ⊆ Xseq j)) ∧
      IsPolymatroidFn f ∧ 0 < f {a} ∧ HasExtremalMargins a Xseq y f := by
  classical
  let I := Unit ⊕ Fin k ⊕ Fin (2 ^ k)
  let a : I := Sum.inl (); let x : Fin k → I := fun t ↦ Sum.inr (Sum.inl t)
  let y : Fin (2 ^ k) → I := fun i ↦ Sum.inr (Sum.inr i)
  let X : Finset I := Finset.univ.image x
  let eMask := maskEquiv k
  let S_idx : Fin (2 ^ k) → Finset (Fin k) := fun i ↦ Finset.univ \ eMask.symm i
  let Xseq : Fin (2 ^ k) → Finset I := fun i ↦ (S_idx i).image x
  have hx_inj : Function.Injective x := fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)
  have hXcard : X.card = k := by
    rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
  have hmask0 : eMask ∅ = ⟨0, Nat.pow_pos (by norm_num)⟩ := Fin.ext (by simp [eMask, maskEquiv])
  have hX0 : Xseq ⟨0, Nat.pow_pos (by norm_num)⟩ = X := by
    simp [Xseq, S_idx, ← hmask0, X]
  have hXsub : ∀ i, Xseq i ⊆ X := fun i ↦ Finset.image_subset_image (Finset.subset_univ _)
  have hnot_sub : ∀ i j, i < j → ¬(Xseq i ⊆ Xseq j) := fun i j hij hsub ↦ by
    have hS_sub : S_idx i ⊆ S_idx j := (Finset.image_subset_image_iff hx_inj).mp hsub
    have hcomp : eMask.symm j ⊆ eMask.symm i := fun t ht ↦ by
      by_contra hnot
      exact (Finset.mem_sdiff.mp (hS_sub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, hnot⟩))).2 ht
    have hsum_le : (eMask (eMask.symm j)).1 ≤ (eMask (eMask.symm i)).1 :=
      Finset.sum_le_sum_of_subset hcomp
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hsum_le
    exact absurd hsum_le (not_le_of_gt hij)
  let Ω := ZMod 2 × (∀ t : Fin k, Finset (Fin t) → ZMod 2)
  let W := Finset (Fin k) → ZMod 2
  let restrSet : ∀ t : Fin k, Finset (Fin k) → Finset (Fin t) := fun t A ↦
    Finset.univ.filter (fun s : Fin t ↦ (⟨s.1, lt_trans s.2 t.2⟩ : Fin k) ∈ A)
  let constW : ZMod 2 →+ W :=
    { toFun := fun c _ ↦ c, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let U : I → (Ω →+ W)
    | Sum.inl () => constW.comp (AddMonoidHom.fst _ _)
    | Sum.inr (Sum.inl t) =>
      { toFun := fun ω A ↦ ω.2 t (restrSet t A), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    | Sum.inr (Sum.inr j) =>
      { toFun := fun ω _ ↦ ω.1 + ∑ t ∈ S_idx j, ω.2 t (restrSet t (S_idx j))
        map_zero' := by ext _; change (0 : ZMod 2) + ∑ t ∈ S_idx j, (0 : ZMod 2) = 0; simp
        map_add' := fun ω₁ ω₂ ↦ by
          ext _
          change (ω₁.1 + ω₂.1) + ∑ t ∈ S_idx j, (ω₁.2 t (restrSet t (S_idx j)) +
              ω₂.2 t (restrSet t (S_idx j))) =
            (ω₁.1 + ∑ t ∈ S_idx j, ω₁.2 t (restrSet t (S_idx j))) +
              (ω₂.1 + ∑ t ∈ S_idx j, ω₂.2 t (restrSet t (S_idx j)))
          rw [Finset.sum_add_distrib]; ring }
  let _ : MeasurableSpace Ω := ⊤; let _ : MeasurableSpace W := ⊤
  let P : Measure Ω := (PMF.uniformFintype Ω).toMeasure
  let f : Finset I → ℝ := fun S ↦
    InformationTheory.subsetEntropyRVReal (fun i ω ↦ U i ω) P S / Real.log 2
  obtain ⟨hf_poly, hf_card⟩ := isPolymatroidFn_log2_entropy U
  dsimp only [f] at hf_card
  let rProj : Ω →+ ZMod 2 := AddMonoidHom.fst _ _
  have hker_a : (U a).ker = rProj.ker := by
    ext ω; exact ⟨fun h ↦ congrFun h ∅, fun h ↦ by ext _; exact h⟩
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hfa_eq_one : f {a} = 1 := by
    dsimp only [f]
    rw [hf_card {a}, card_range_singleton_eq_two U a rProj hker_a
      ⟨(1, 0), by change (1 : ZMod 2) ≠ 0; decide⟩]
    simp [div_self hlog2]
  have hcond_i : ∀ i : Fin (2 ^ k), setCond f {a} (insert (y i) (Xseq i)) = 0 := fun i ↦ by
    rw [setCond_apply, Finset.singleton_union, sub_eq_zero]
    dsimp only [f]; rw [hf_card, hf_card]; congr 2; refine congrArg Nat.cast ?_
    refine card_range_insert_eq_of_ker_le U a (insert (y i) (Xseq i)) fun ω hω ↦ ?_
    have hy0 : ω.1 + ∑ t ∈ S_idx i, ω.2 t (restrSet t (S_idx i)) = 0 :=
      congrFun (hω (y i) (Finset.mem_insert_self _ _)) ∅
    have hsum0 : ∑ t ∈ S_idx i, ω.2 t (restrSet t (S_idx i)) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by
        have hxt := hω (x t) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x ht))
        let A := (restrSet t (S_idx i)).image
          (fun s : Fin t ↦ (⟨s.1, lt_trans s.2 t.2⟩ : Fin k))
        have hrestr_eq : restrSet t A = restrSet t (S_idx i) := by
          ext s
          simp only [restrSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, A]
          exact ⟨fun ⟨s', hs', hss'⟩ ↦ Fin.ext (congrArg Fin.val hss') ▸ hs',
            fun hs ↦ ⟨s, hs, rfl⟩⟩
        have hxt' := congrFun hxt A; rw [Pi.zero_apply] at hxt'
        simpa [U, x, hrestr_eq] using hxt'
    rw [hsum0, add_zero] at hy0; ext _; exact hy0
  have hcond_ii : ∀ (i : ℕ), 1 ≤ i → ∀ him : i < 2 ^ k,
      setCond f {a} (Xseq ⟨i, him⟩ ∪ Finset.image y (Finset.Iio ⟨i, him⟩)) = f {a} :=
    fun i _ him ↦ by
      let idx : Fin (2 ^ k) := ⟨i, him⟩
      let S := Xseq idx ∪ Finset.image y (Finset.Iio idx)
      let v₀ : Ω := (1, fun t L ↦
        if t ∉ S_idx idx ∧ ∀ s ∈ L, (⟨s.1, lt_trans s.2 t.2⟩ : Fin k) ∈ S_idx idx then 1 else 0)
      have hv₀ : ∀ z ∈ S, U z v₀ = 0 := fun z hz ↦ by
        rcases Finset.mem_union.mp hz with hzX | hzY
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hzX
          ext A; change v₀.2 t (restrSet t A) = 0; simp [v₀, ht]
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hzY
          have hne : (S_idx j \ S_idx idx).Nonempty := Finset.sdiff_nonempty.mpr fun hsub ↦
            hnot_sub j idx (Finset.mem_Iio.mp hj) (Finset.image_subset_image hsub)
          let t₀ : Fin k := (S_idx j \ S_idx idx).min' hne
          have ht₀_j : t₀ ∈ S_idx j := (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).1
          have ht₀_not_i : t₀ ∉ S_idx idx := (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).2
          have hsum_one : ∑ t ∈ S_idx j, v₀.2 t (restrSet t (S_idx j)) = 1 := by
            refine (Finset.sum_eq_single t₀ (fun t ht hne_t ↦ ?_)
              (fun habs ↦ absurd ht₀_j habs)).trans ?_
            · by_cases hti : t ∈ S_idx idx
              · simp [v₀, hti]
              · have ht₀_lt : t₀ < t := lt_of_le_of_ne
                  (Finset.min'_le _ t (Finset.mem_sdiff.mpr ⟨ht, hti⟩)) (Ne.symm hne_t)
                let s₀ : Fin t := ⟨t₀.1, ht₀_lt⟩
                have hs₀ : s₀ ∈ restrSet t (S_idx j) := by
                  simpa only [restrSet, Finset.mem_filter, Finset.mem_univ, true_and, s₀]
                    using ht₀_j
                simp only [v₀, ite_eq_right_iff]; rintro ⟨_, hall⟩
                exact absurd (hall s₀ hs₀) (by simpa [s₀] using ht₀_not_i)
            · simp only [v₀, ht₀_not_i, not_false_eq_true, true_and, ite_eq_left_iff, not_forall]
              intro ⟨s, hs⟩
              have hs_j : (⟨s.1, lt_trans s.2 t₀.2⟩ : Fin k) ∈ S_idx j :=
                (Finset.mem_filter.mp hs.1).2
              exact absurd (Finset.min'_le _ _ (Finset.mem_sdiff.mpr ⟨hs_j, hs.2⟩))
                (not_le_of_gt s.2)
          ext _; change v₀.1 + ∑ t ∈ S_idx j, v₀.2 t (restrSet t (S_idx j)) = 0
          rw [hsum_one]; change (1 : ZMod 2) + 1 = 0; decide
      have hcard_ins := card_range_addMonoidHom_eq_two_mul U a S rProj hker_a
        ⟨v₀, hv₀, by change (1 : ZMod 2) ≠ 0; decide⟩
      have _ : Nonempty (AddMonoidHom.pi (fun i : ↥S ↦ U i.1)).range := ⟨0⟩
      rw [setCond_apply, Finset.singleton_union, hfa_eq_one]; dsimp only [f]
      rw [hf_card (insert a S), hf_card S, hcard_ins, Nat.cast_mul, Nat.cast_ofNat,
        Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), add_div,
        div_self hlog2]; ring
  exact ⟨a, X, Xseq, y, f, hXcard, hX0, hXsub, hnot_sub, hf_poly, hfa_eq_one ▸ zero_lt_one,
    (hasExtremalMargins_iff _ _ _ _).mpr ⟨hcond_i, hcond_ii⟩⟩

/-- For every `k ≥ 1`, `((2 ^ k - 1 : ℕ) : ℝ) / (k : ℝ) ≤ lambdaRatio (1 + k + 2 ^ k)`. -/
theorem two_pow_sub_one_div_le_lambdaRatio (k : ℕ) (hk : 1 ≤ k) :
    ((2 ^ k - 1 : ℕ) : ℝ) / (k : ℝ) ≤ lambdaRatio (1 + k + 2 ^ k) := by
  obtain ⟨a, X, Xseq, y, f, hXcard, hX0, hXsub, _, hf_poly, hfa, hM⟩ :=
    exists_polymatroid_hasExtremalMargins k
  obtain ⟨g, h, hg_red, hh_poly, _, hga, hsum⟩ := exists_isReduced_decomp hf_poly hfa
  have hMg : HasExtremalMargins a Xseq y g :=
    hasExtremalMargins_of_decomp hg_red.isPolymatroidFn hh_poly hsum hM
  have hratio := singletonRatio_ge_of_hasExtremalMargins hg_red.isPolymatroidFn
    Nat.one_le_two_pow hX0 hXsub hMg hga (hXcard.symm ▸ hk)
  rw [hXcard] at hratio
  have hcard : Fintype.card (Unit ⊕ Fin k ⊕ Fin (2 ^ k)) = 1 + k + 2 ^ k := by simp [add_assoc]
  exact hratio.trans (singletonRatio_le_lambdaRatio hcard hg_red hga)

/-- The 4-element `ZMod 2` entropic witness (`a = w`, `b = (u, v)`, `c = u + w`, `d = v + w`) is
`a`-reduced with `f {b} / f {a} = 2`, establishing `2 ≤ lambdaRatio 4`. -/
theorem two_le_lambdaRatio_four : 2 ≤ lambdaRatio 4 := by
  classical
  let Ω := Fin 3 → ZMod 2; let W := ZMod 2 × ZMod 2
  let p : Fin 3 → (Ω →+ ZMod 2) := fun k ↦
    { toFun := fun ω ↦ ω k, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let U : Fin 4 → (Ω →+ W)
    | 0 => (p 2).prod 0 | 1 => (p 0).prod (p 1)
    | 2 => (p 0 + p 2).prod 0 | 3 => (p 1 + p 2).prod 0
  let _ : MeasurableSpace Ω := ⊤; let _ : MeasurableSpace W := ⊤
  let P : Measure Ω := (PMF.uniformFintype Ω).toMeasure
  let f : Finset (Fin 4) → ℝ := fun S ↦
    InformationTheory.subsetEntropyRVReal (fun i ω ↦ U i ω) P S / Real.log 2
  obtain ⟨hf_poly, hf_card⟩ := isPolymatroidFn_log2_entropy U
  dsimp only [f] at hf_card
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hcard_inj : ∀ S : Finset (Fin 4),
      (∀ ω : Ω, (∀ i ∈ S, U i ω = 0) → ω = 0) → f S = 3 := fun S hker0 ↦ by
    let L := AddMonoidHom.pi (fun i : ↥S ↦ U i.1)
    have hinj : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun ω hω ↦
      hker0 ω fun i hi ↦ congrFun hω ⟨i, hi⟩
    have hbij : Function.Bijective L.rangeRestrict := ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      fun y ↦ ⟨y.2.choose, Subtype.ext y.2.choose_spec⟩⟩
    have hr : Nat.card L.range = 8 := by
      rw [← Nat.card_congr (Equiv.ofBijective L.rangeRestrict hbij),
        Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_num
    have hpow : ((Nat.card L.range : ℕ) : ℝ) = 2 ^ (3 : ℕ) := by rw [hr]; norm_num
    dsimp only [f]; rw [hf_card S, hpow, Real.log_pow]; field_simp [hlog2]; norm_num
  have hcard_zmod2 : ∀ (a : Fin 4) (e : Ω →+ ZMod 2), U a = e.prod 0 →
      (∃ v₀ : Ω, e v₀ ≠ 0) → f {a} = 1 := fun a e hU hv₀ ↦ by
    have hker : (U a).ker = e.ker := by
      ext ω; rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, hU]
      exact Prod.mk_eq_zero.trans (and_iff_left rfl)
    dsimp only [f]; rw [hf_card {a}, card_range_singleton_eq_two U a e hker hv₀]
    simp [div_self hlog2]
  have hf0 : f {0} = 1 := hcard_zmod2 0 (p 2) rfl ⟨![0, 0, 1], by decide⟩
  have hf2 : f {2} = 1 := hcard_zmod2 2 (p 0 + p 2) rfl ⟨![1, 0, 0], by decide⟩
  have hf3 : f {3} = 1 := hcard_zmod2 3 (p 1 + p 2) rfl ⟨![0, 1, 0], by decide⟩
  have hf1 : f {1} = 2 := by
    let L := AddMonoidHom.pi (fun i : ↥({1} : Finset (Fin 4)) ↦ U i.1)
    have hsurj : Function.Surjective L := fun g ↦
      ⟨![(g ⟨1, Finset.mem_singleton_self 1⟩).1, (g ⟨1, Finset.mem_singleton_self 1⟩).2, 0],
        funext fun ⟨i, hi⟩ ↦ by obtain rfl := Finset.mem_singleton.mp hi; exact Prod.ext rfl rfl⟩
    let eR : L.range ≃ (↥({1} : Finset (Fin 4)) → W) :=
      ⟨fun y ↦ y.1, fun g ↦ ⟨g, hsurj g⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hr4 : ((Nat.card L.range : ℕ) : ℝ) = 2 ^ (2 : ℕ) := by
      rw [Nat.card_congr eR, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe,
        Finset.card_singleton, pow_one, Fintype.card_prod, ZMod.card]; norm_num
    dsimp only [f]; rw [hf_card {1}, hr4, Real.log_pow]; field_simp [hlog2]; norm_num
  have hker_eq : ∀ ω : Ω, ω 0 = 0 → ω 1 = 0 → ω 2 = 0 → ω = 0 := fun ω h0 h1 h2 ↦ by
    ext i; fin_cases i <;> first | exact h0 | exact h1 | exact h2
  have hU0 : ∀ {ω : Ω}, U 0 ω = 0 → ω 2 = 0 := fun h ↦ congrArg Prod.fst h
  have hU1 : ∀ {ω : Ω}, U 1 ω = 0 → ω 0 = 0 ∧ ω 1 = 0 :=
    fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hU2 : ∀ {ω : Ω}, U 2 ω = 0 → ω 0 + ω 2 = 0 := fun h ↦ congrArg Prod.fst h
  have hU3 : ∀ {ω : Ω}, U 3 ω = 0 → ω 1 + ω 2 = 0 := fun h ↦ congrArg Prod.fst h
  have hf01 : f {0, 1} = 3 := hcard_inj {0, 1} fun ω hω ↦
    let h1 := hU1 (hω 1 (by decide))
    hker_eq ω h1.1 h1.2 (hU0 (hω 0 (by decide)))
  have hf12 : f {1, 2} = 3 := hcard_inj {1, 2} fun ω hω ↦
    let h1 := hU1 (hω 1 (by decide))
    hker_eq ω h1.1 h1.2 (by simpa [h1.1] using hU2 (hω 2 (by decide)))
  have hf13 : f {1, 3} = 3 := hcard_inj {1, 3} fun ω hω ↦
    let h1 := hU1 (hω 1 (by decide))
    hker_eq ω h1.1 h1.2 (by simpa [h1.2] using hU3 (hω 3 (by decide)))
  have hf023 : f {0, 2, 3} = 3 := hcard_inj {0, 2, 3} fun ω hω ↦
    let h0 := hU0 (hω 0 (by decide))
    hker_eq ω (by simpa [h0] using hU2 (hω 2 (by decide)))
      (by simpa [h0] using hU3 (hω 3 (by decide))) h0
  have hfuniv : f Finset.univ = 3 := hcard_inj Finset.univ fun ω hω ↦
    let h1 := hU1 (hω 1 (Finset.mem_univ 1))
    hker_eq ω h1.1 h1.2 (hU0 (hω 0 (Finset.mem_univ 0)))
  have hf_sub3 : ∀ A : Finset (Fin 4), ({1, 2} ⊆ A ∨ {1, 3} ⊆ A) → f A = 3 := fun A hA ↦
    le_antisymm ((hf_poly.monotone (Finset.subset_univ _)).trans_eq hfuniv)
      (hA.elim (fun h ↦ hf12.symm.trans_le (hf_poly.monotone h))
        (fun h ↦ hf13.symm.trans_le (hf_poly.monotone h)))
  have hf_red : IsReduced f 0 := by
    refine isReduced_iff.mpr ⟨hf_poly, fun g h hg hh h_ind hsum S ↦ ?_⟩
    have hh0 : h {0} = 0 := (indepOf_iff_singleton_eq_zero hh).mp h_ind
    have hg0 : g {0} = 1 := by linarith [hsum {0}, hf0]
    have hmut0 : ∀ A B : Finset (Fin 4), f A + f B = f (A ∪ B) → g (A ∪ B) = g A + g B :=
      fun A B hab ↦ by
        have h1 := hh.setMut_nonneg A B; have h2 := hg.setMut_nonneg A B
        simp only [setMut_apply] at h1 h2; linarith [hsum A, hsum B, hsum (A ∪ B)]
    have hcond0 : ∀ B : Finset (Fin 4), f (insert 0 B) = f B → setCond g {0} B = 0 :=
      fun B hB ↦ by
        have h1 := hg.setCond_nonneg {0} B; have h2 := hh.setCond_nonneg {0} B
        simp only [setCond_apply, Finset.singleton_union] at h1 h2 ⊢
        linarith [hsum (insert 0 B), hsum B]
    have hg01 : g {0, 1} = 1 + g {1} := by
      have hm := hmut0 {0} {1} (by change f {0} + f {1} = f {0, 1}; linarith)
      change g {0, 1} = g {0} + g {1} at hm; linarith
    have hh_pair : ∀ j : Fin 4, f {j} = 1 → f {1, j} = 3 → f {0, 1, j} = 3 → h {j} = 0 :=
      fun j hfj hf1j hf01j ↦ by
        have hu1 : ({1} ∪ {j} : Finset (Fin 4)) = {1, j} := Finset.singleton_union _ _
        have hu2 : ({0} ∪ {1, j} : Finset (Fin 4)) = {0, 1, j} := Finset.singleton_union _ _
        have hg1j : g {1, j} = g {1} + g {j} := by
          have hm := hmut0 {1} {j} (by rw [hu1]; linarith); rwa [hu1] at hm
        have hc := hcond0 {1, j} (by rw [← Finset.singleton_union, hu2]; linarith)
        rw [setCond_apply, hu2] at hc
        have hmono := hg.monotone (show ({0, 1} : Finset (Fin 4)) ⊆ {0, 1, j} by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
        linarith [hsum {j}, hh.nonneg {j}]
    have hh2 := hh_pair 2 hf2 hf12 (hf_sub3 {0, 1, 2} (Or.inl (by decide)))
    have hh3 := hh_pair 3 hf3 hf13 (hf_sub3 {0, 1, 3} (Or.inr (by decide)))
    have hh23 : h {2, 3} = 0 := le_antisymm
      ((hh.le_sum_singleton {2, 3}).trans_eq (by rw [Finset.sum_pair (by decide), hh2, hh3,
        add_zero])) (hh.nonneg {2, 3})
    have hh023 : h {0, 2, 3} = 0 := by
      have h0 := indepOf_iff_all.mp h_ind {2, 3}
      change h {0, 2, 3} = h {2, 3} at h0; rw [h0, hh23]
    have hguniv : g Finset.univ = 3 := by
      have h1 := hg.monotone (Finset.subset_univ ({0, 2, 3} : Finset (Fin 4)))
      linarith [hsum {0, 2, 3}, hf023, hsum Finset.univ, hfuniv, hh.nonneg Finset.univ]
    have hg123 : g {1, 2, 3} = 3 := by
      have hcond12 := hcond0 {1, 2} (by linarith [hf_sub3 {0, 1, 2} (Or.inl (by decide)), hf12])
      have h0 : setCond g {0} {1, 2, 3} = 0 := le_antisymm
        ((hg.setCond_anti_right {0} (show ({1, 2} : Finset (Fin 4)) ⊆ {1, 2, 3} by decide))
          |>.trans_eq hcond12) (hg.setCond_nonneg {0} {1, 2, 3})
      have hu : ({0} ∪ {1, 2, 3} : Finset (Fin 4)) = Finset.univ := by decide
      rw [setCond_apply, hu] at h0; linarith
    have hh1 : h {1} = 0 := by
      have hle := hh.monotone (show ({1} : Finset (Fin 4)) ⊆ {1, 2, 3} by decide)
      linarith [hsum {1, 2, 3}, hf_sub3 {1, 2, 3} (Or.inl (by decide)), hh.nonneg {1}]
    have hh_sing : ∀ i : Fin 4, h {i} = 0 := fun i ↦ by fin_cases i <;> assumption
    exact le_antisymm
      ((hh.le_sum_singleton S).trans_eq (Finset.sum_eq_zero fun i _ ↦ hh_sing i))
      (hh.nonneg S)
  have hdiv : f {1} / f {0} = 2 := by rw [hf1, hf0, div_one]
  exact (hdiv ▸ div_le_singletonRatio f 0 1).trans
    (singletonRatio_le_lambdaRatio (Fintype.card_fin 4) hf_red (by rw [hf0]; norm_num))

end EntropicConstruction

/-! ### 3. Full lower bound `n / (2 * log₂ n) ≤ λ_n` for all `n ≥ 2` -/

section MainLowerBound

private lemma div_two_mul_logb_le_of_pow_le {n a b : ℕ} (hn : 2 ≤ n) (hb : 1 ≤ b)
    (hpow : 2 ^ (b * n) ≤ n ^ (2 * a)) :
    (n : ℝ) / (2 * Real.logb 2 n) ≤ (a : ℝ) / (b : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) (by exact_mod_cast hn)
  have hlog_le : ((b * n : ℕ) : ℝ) * Real.log 2 ≤ ((2 * a : ℕ) : ℝ) * Real.log (n : ℝ) := by
    simpa only [Real.log_pow] using Real.log_le_log (by positivity)
      (by exact_mod_cast hpow : ((2 : ℝ) ^ (b * n)) ≤ (n : ℝ) ^ (2 * a))
  push_cast at hlog_le
  rw [div_le_div_iff₀ (mul_pos (by norm_num) hlogb) (Nat.cast_pos.mpr hb), Real.logb,
    show (a : ℝ) * (2 * (Real.log (n : ℝ) / Real.log 2)) =
      (2 * (a : ℝ) * Real.log (n : ℝ)) / Real.log 2 by ring,
    le_div_iff₀ hlog2]
  linarith

private lemma div_log_monoOn_Ici_three :
    MonotoneOn (fun x : ℝ ↦ x / Real.log x) (Set.Ici 3) := by
  have hlog1 : ∀ x ∈ Set.Ici (3 : ℝ), 1 < Real.log x := fun x hx ↦ by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans_le hx)
  have hderiv : ∀ x ∈ interior (Set.Ici (3 : ℝ)), HasDerivAt (fun t : ℝ ↦ t / Real.log t)
      ((1 * Real.log x - x * x⁻¹) / (Real.log x) ^ 2) x := fun x hx ↦ by
    rw [interior_Ici] at hx
    exact (hasDerivAt_id x).div (Real.hasDerivAt_log (lt_trans (by norm_num) hx).ne')
      (zero_lt_one.trans (hlog1 x hx.le)).ne'
  refine monotoneOn_of_deriv_nonneg (convex_Ici 3)
    (continuousOn_id.div (Real.continuousOn_log.mono fun x hx ↦
      (lt_of_lt_of_le (by norm_num) hx).ne') fun x hx ↦ (zero_lt_one.trans (hlog1 x hx)).ne')
    (fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
  rw [(hderiv x hx).deriv]; rw [interior_Ici] at hx
  rw [mul_inv_cancel₀ (lt_trans (by norm_num) hx).ne', one_mul]
  exact div_nonneg (sub_nonneg.mpr (hlog1 x hx.le).le) (sq_nonneg _)

private lemma quad_add_le_two_pow_succ (k : ℕ) (hk : 4 ≤ k) :
    k ^ 2 + 3 * k + 2 ≤ 2 ^ (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2k : 2 * k + 4 ≤ 2 ^ (k + 1) := by
      clear ih; induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ m hm ihm => have := Nat.le_self_pow (Nat.succ_ne_zero m) 2; rw [pow_succ']; omega
    calc (k + 1) ^ 2 + 3 * (k + 1) + 2 = (k ^ 2 + 3 * k + 2) + (2 * k + 4) := by ring
      _ ≤ 2 ^ (k + 1) + 2 ^ (k + 1) := Nat.add_le_add ih h2k
      _ = 2 ^ (k + 1 + 1) := by rw [pow_succ', pow_succ']; ring

/-- Main lower bound on the singleton-ratio supremum: for every `n ≥ 2`,
`(n : ℝ) / (2 * Real.logb 2 n) ≤ lambdaRatio n`. -/
theorem div_two_mul_logb_le_lambdaRatio {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) / (2 * Real.logb 2 n) ≤ lambdaRatio n := by
  by_cases h15 : n ≤ 15
  · by_cases h3 : n ≤ 3
    · have hdiv := div_two_mul_logb_le_of_pow_le hn (by norm_num)
        (by interval_cases n <;> norm_num : 2 ^ (1 * n) ≤ n ^ (2 * 1))
      norm_num at hdiv; exact hdiv.trans (one_le_lambdaRatio (by omega))
    · have hdiv := div_two_mul_logb_le_of_pow_le hn (by norm_num)
        (by interval_cases n <;> norm_num : 2 ^ (1 * n) ≤ n ^ (2 * 2))
      norm_num at hdiv
      exact hdiv.trans (two_le_lambdaRatio_four.trans (lambdaRatio_mono (by norm_num) (by omega)))
  · by_cases h20 : n ≤ 20
    · have hdiv := div_two_mul_logb_le_of_pow_le hn (by norm_num)
        (by interval_cases n <;> norm_num : 2 ^ (3 * n) ≤ n ^ (2 * 7))
      norm_num at hdiv
      have hk3 := two_pow_sub_one_div_le_lambdaRatio 3 (by norm_num); norm_num at hk3
      exact hdiv.trans (hk3.trans (lambdaRatio_mono (by norm_num) (by omega)))
    · have hex : ∃ j : ℕ, n < 1 + (j + 1) + 2 ^ (j + 1) :=
        ⟨n, by have := Nat.lt_two_pow_self (n := n + 1); omega⟩
      classical
      let k : ℕ := Nat.find hex
      have hk_spec : n < 1 + (k + 1) + 2 ^ (k + 1) := Nat.find_spec hex
      have hk4 : 4 ≤ k := by
        by_contra hlt; have hk3 : k ≤ 3 := by omega
        have : 1 + (k + 1) + 2 ^ (k + 1) ≤ 21 := by interval_cases k <;> norm_num
        omega
      have hk_lower : 1 + k + 2 ^ k ≤ n := by
        have hmin := Nat.find_min hex (show k - 1 < k by omega)
        rw [show k - 1 + 1 = k by omega] at hmin; omega
      let M : ℕ := k + 1 + 2 ^ (k + 1)
      have hn_le_MR : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by dsimp [M]; omega : n ≤ M)
      have h3_le_n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hmono_logb : (n : ℝ) / (2 * Real.logb 2 (n : ℝ)) ≤
          (M : ℝ) / (2 * Real.logb 2 (M : ℝ)) := by
        have hrew : ∀ x : ℝ, x / (2 * Real.logb 2 x) = (Real.log 2 / 2) * (x / Real.log x) :=
          fun x ↦ by rw [Real.logb]; field_simp [hlog2.ne']
        rw [hrew, hrew]
        exact mul_le_mul_of_nonneg_left
          (div_log_monoOn_Ici_three h3_le_n (h3_le_n.trans hn_le_MR) hn_le_MR)
          (div_nonneg hlog2.le (by norm_num))
      have hk1_lt_logb : ((k + 1 : ℕ) : ℝ) < Real.logb 2 (M : ℝ) := by
        have hM_gt : (2 : ℝ) ^ (k + 1) < (M : ℝ) := by
          exact_mod_cast (show 2 ^ (k + 1) < M by dsimp [M]; omega)
        rw [show ((k + 1 : ℕ) : ℝ) = Real.logb 2 ((2 : ℝ) ^ (k + 1)) by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one], Real.logb, Real.logb]
        exact div_lt_div_of_pos_right (Real.log_lt_log (by positivity) hM_gt) hlog2
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
      have hlogb_lt : (M : ℝ) / (2 * Real.logb 2 (M : ℝ)) ≤
          (M : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left hM_pos.le (by positivity) (by linarith)
      have halg : (M : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) ≤ ((2 ^ k - 1 : ℕ) : ℝ) / (k : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast (by omega : 0 < k) : (0 : ℝ) < k)]
        have hM_nat : M * k ≤ (2 ^ k - 1) * (2 * (k + 1)) := by
          dsimp [M]; zify [Nat.one_le_two_pow (n := k)]
          have hq : (k : ℤ) ^ 2 + 3 * (k : ℤ) + 2 ≤ (2 : ℤ) ^ (k + 1) := by
            exact_mod_cast quad_add_le_two_pow_succ k hk4
          have hp : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ']
          nlinarith [hq, hp]
        exact_mod_cast hM_nat
      exact hmono_logb.trans (hlogb_lt.trans (halg.trans ((two_pow_sub_one_div_le_lambdaRatio k
        (by omega)).trans (lambdaRatio_mono (show 1 ≤ 1 + k + 2 ^ k by omega) hk_lower))))

end MainLowerBound

end Papers.arxiv_2604_23634

end
