module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Biswas, Jihun Hwang, Hemanta K.
   Maji, Ilya D. Shkredov, Xiuyu Ye, "Energy Estimation of the Hamming Slice and its
   Applications", arXiv:2609.08056 (v1), https://arxiv.org/abs/2609.08056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.MulChar.Duality
import TauCeti.NumberTheory.GaussSum.Basic

/-!
# Multiplicative Subgroup Comparison in `𝔽_pˣ` (Alon--Bourgain 2014, Lemma 2.7)

Formalizes the multiplicative subgroup comparison in `intro.tex`
(lines 229--240): the square-root character-sum bound of Alon--Bourgain (2014, Lemma 2.7),
Fourier-analytic ternary representation error, and binary sumset complement bound
`|𝔽_p \ supp(H + H)| ≤ p ^ 3 / |H| ^ 3`, together with a joint non-vacuity witness at `p = 7`.

## Main declarations

* `mulSubgroupFinset`, `mulSubgroupFinset_def`, `mem_mulSubgroupFinset_iff`,
  `card_mulSubgroupFinset`.
* `zmodUnitDilate`, `zmodUnitDilate_def`, `mem_zmodUnitDilate_iff`, `card_zmodUnitDilate`.
* `zmodRepCount`, `zmodRepCount_def`, `zmodRepCount_apply`, `zmodRepSupport`,
  `zmodRepSupport_def`, `mem_zmodRepSupport_iff`, `mem_zmodRepSupport_two_iff`,
  `zmodRepSupport_two_eq_add`.
* `mulSubgroup_charSum_bound`, `mulSubgroup_ternary_repCount_sub_le`,
  `mulSubgroup_card_sdiff_repSupport_le`, `mulSubgroup_card_sdiff_add_le`, `nonvacuity_mulSubgroup`.

## Source correspondence

* `intro.tex` (lines 229--240, citing Alon--Bourgain 2014
  Lemma 2.7) — `mulSubgroup_charSum_bound`, `mulSubgroup_ternary_repCount_sub_le`,
  `mulSubgroup_card_sdiff_repSupport_le`, `mulSubgroup_card_sdiff_add_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_08056

open scoped Pointwise

/-! ### 1. Subgroup sets, unit dilates, and representation counts in `ZMod p` -/

/-- The finite subset of `ZMod p` consisting of the unit images of elements of `H`. -/
noncomputable def mulSubgroupFinset {p : ℕ} [NeZero p] (H : Subgroup (ZMod p)ˣ) :
    Finset (ZMod p) :=
  (Set.toFinite {x : ZMod p | ∃ u ∈ H, (u : ZMod p) = x}).toFinset

theorem mulSubgroupFinset_def {p : ℕ} [NeZero p] (H : Subgroup (ZMod p)ˣ) :
    mulSubgroupFinset H =
      (Set.toFinite {x : ZMod p | ∃ u ∈ H, (u : ZMod p) = x}).toFinset := by rfl

@[simp] theorem mem_mulSubgroupFinset_iff {p : ℕ} [NeZero p] {H : Subgroup (ZMod p)ˣ}
    {x : ZMod p} :
    x ∈ mulSubgroupFinset H ↔ ∃ u ∈ H, (u : ZMod p) = x := by
  simp [mulSubgroupFinset]

@[simp] theorem card_mulSubgroupFinset {p : ℕ} [NeZero p] (H : Subgroup (ZMod p)ˣ) :
    (mulSubgroupFinset H).card = Nat.card H := by
  classical
  have heq : mulSubgroupFinset H =
      (Finset.univ.filter (· ∈ H)).map ⟨Units.val, Units.val_injective⟩ := by
    ext x; simp [mem_mulSubgroupFinset_iff]
  rw [heq, Finset.card_map, Nat.card_eq_fintype_card,
    Fintype.card_of_subtype (Finset.univ.filter (· ∈ H)) (fun _ ↦ by simp)]

/-- Unit dilate `u A = {u * x : x ∈ A}` of a subset `A ⊆ ZMod p` by a unit `u ∈ (ZMod p)ˣ`. -/
def zmodUnitDilate {p : ℕ} (u : (ZMod p)ˣ) (A : Finset (ZMod p)) : Finset (ZMod p) :=
  A.map ⟨fun x ↦ (u : ZMod p) * x, fun _ _ h ↦ (Units.mul_right_inj u).mp h⟩

theorem zmodUnitDilate_def {p : ℕ} (u : (ZMod p)ˣ) (A : Finset (ZMod p)) :
    zmodUnitDilate u A =
      A.map ⟨fun x ↦ (u : ZMod p) * x, fun _ _ h ↦ (Units.mul_right_inj u).mp h⟩ := by rfl

@[simp] theorem mem_zmodUnitDilate_iff {p : ℕ} {u : (ZMod p)ˣ} {A : Finset (ZMod p)}
    {y : ZMod p} :
    y ∈ zmodUnitDilate u A ↔ ∃ x ∈ A, (u : ZMod p) * x = y := by
  rw [zmodUnitDilate, Finset.mem_map]; rfl

@[simp] theorem card_zmodUnitDilate {p : ℕ} (u : (ZMod p)ˣ) (A : Finset (ZMod p)) :
    (zmodUnitDilate u A).card = A.card := by simp [zmodUnitDilate]

/-- The `k`-fold representation count `r_{A_0 + ... + A_{k-1}}(x)` in `ZMod p`. -/
def zmodRepCount {p k : ℕ} (A : Fin k → Finset (ZMod p)) (x : ZMod p) : ℕ :=
  ((Fintype.piFinset A).filter (fun a ↦ ∑ i, a i = x)).card

theorem zmodRepCount_def {p k : ℕ} (A : Fin k → Finset (ZMod p)) :
    zmodRepCount A = fun x ↦ ((Fintype.piFinset A).filter (fun a ↦ ∑ i, a i = x)).card := by
  rfl

@[simp] theorem zmodRepCount_apply {p k : ℕ} (A : Fin k → Finset (ZMod p)) (x : ZMod p) :
    zmodRepCount A x = ((Fintype.piFinset A).filter (fun a ↦ ∑ i, a i = x)).card := by rfl

/-- The support `supp(A_0 + ... + A_{k-1}) = {x ∈ ZMod p : r_{A_0 + ... + A_{k-1}}(x) > 0}`. -/
def zmodRepSupport {p k : ℕ} (A : Fin k → Finset (ZMod p)) : Finset (ZMod p) :=
  (Fintype.piFinset A).image (fun a ↦ ∑ i, a i)

theorem zmodRepSupport_def {p k : ℕ} (A : Fin k → Finset (ZMod p)) :
    zmodRepSupport A = (Fintype.piFinset A).image (fun a ↦ ∑ i, a i) := by rfl

@[simp] theorem mem_zmodRepSupport_iff {p k : ℕ} {A : Fin k → Finset (ZMod p)} {x : ZMod p} :
    x ∈ zmodRepSupport A ↔ 0 < zmodRepCount A x := by
  rw [zmodRepSupport, Finset.mem_image, zmodRepCount_apply, Finset.card_pos,
    Finset.filter_nonempty_iff]

/-- Membership in `zmodRepSupport ![A₁, A₂]` coincides with membership in `A₁ + A₂`. -/
theorem mem_zmodRepSupport_two_iff {p : ℕ} (A₁ A₂ : Finset (ZMod p)) (x : ZMod p) :
    x ∈ zmodRepSupport ![A₁, A₂] ↔ x ∈ A₁ + A₂ := by
  rw [mem_zmodRepSupport_iff, zmodRepCount_apply, Finset.card_pos, Finset.filter_nonempty_iff,
    Finset.mem_add]
  refine ⟨fun ⟨a, ha, hsum⟩ ↦ ?_, fun ⟨a₁, ha₁, a₂, ha₂, hsum⟩ ↦ ?_⟩
  · rw [Fintype.mem_piFinset] at ha
    exact ⟨a 0, ha 0, a 1, ha 1, (Fin.sum_univ_two a).symm.trans hsum⟩
  · refine ⟨![a₁, a₂], Fintype.mem_piFinset.mpr fun i ↦ ?_, (Fin.sum_univ_two _).trans hsum⟩
    fin_cases i <;> assumption

/-- For two summands, `zmodRepSupport ![A₁, A₂]` equals the pointwise sumset `A₁ + A₂`. -/
theorem zmodRepSupport_two_eq_add {p : ℕ} (A₁ A₂ : Finset (ZMod p)) :
    zmodRepSupport ![A₁, A₂] = A₁ + A₂ :=
  Finset.ext (mem_zmodRepSupport_two_iff A₁ A₂)

/-! ### 2. Alon--Bourgain (2014) Lemma 2.7 character-sum bound -/

private lemma norm_gaussSum_mulShift_le {p : ℕ} [NeZero p] (hp : Nat.Prime p)
    (χ : MulChar (ZMod p) ℂ) {t : ZMod p} (ht : t ≠ 0) :
    ‖gaussSum χ (ZMod.stdAddChar.mulShift t)‖ ≤ Real.sqrt p := by
  have : Fact p.Prime := ⟨hp⟩
  let ut : (ZMod p)ˣ := Units.mk0 t ht
  have hut : (ut : ZMod p) = t := Units.val_mk0 ht
  have hshift : gaussSum χ (ZMod.stdAddChar.mulShift t) =
      χ⁻¹ (ut : ZMod p) * gaussSum χ (ZMod.stdAddChar (N := p)) := by
    simpa [hut] using gaussSum_mulShift_eq χ (ZMod.stdAddChar (N := p)) ut
  have hunit_norm : ‖(χ⁻¹ (ut : ZMod p) : ℂ)‖ = 1 := by
    have hmul : χ⁻¹ (ut : ZMod p) * star (χ⁻¹ (ut : ZMod p)) = 1 := by
      rw [MulChar.star_apply', inv_inv, ← MulChar.mul_apply, inv_mul_cancel,
        MulChar.one_apply ut.isUnit]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hmul
    have hsq : ‖(χ⁻¹ (ut : ZMod p) : ℂ)‖ ^ 2 = 1 := by exact_mod_cast hmul
    nlinarith [norm_nonneg (χ⁻¹ (ut : ZMod p))]
  by_cases hχ : χ = 1
  · subst hχ
    have hne1 : (ZMod.stdAddChar (N := p)) ≠ 1 := fun h ↦ by
      have h1 : ZMod.stdAddChar (1 : ZMod p) = 1 := by simp [h]
      exact one_ne_zero
        ((AddChar.IsPrimitive.zmod_char_eq_one_iff p (ZMod.isPrimitive_stdAddChar p) 1).mp h1)
    rw [hshift, gaussSum_one_left hne1, norm_mul, hunit_norm, one_mul, norm_neg, norm_one]
    exact Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_le)
  · have hnorm : ‖gaussSum χ (ZMod.stdAddChar (N := p))‖ = Real.sqrt p := by
      simpa [ZMod.card] using TauCeti.norm_gaussSum hχ (ZMod.isPrimitive_stdAddChar p)
    rw [hshift, norm_mul, hunit_norm, one_mul, hnorm]

/-- **Alon--Bourgain (2014), Lemma 2.7 (`intro.tex:231`)**: for a prime `p`, a multiplicative
subgroup `H ≤ (ZMod p)ˣ`, and any nonzero frequency `t ≠ 0`, the additive character sum over `H`
satisfies `‖∑ x ∈ mulSubgroupFinset H, ZMod.stdAddChar (t * x)‖ ≤ Real.sqrt p`. -/
theorem mulSubgroup_charSum_bound {p : ℕ} [NeZero p] (hp : Nat.Prime p)
    (H : Subgroup (ZMod p)ˣ) {t : ZMod p} (ht : t ≠ 0) :
    ‖∑ x ∈ mulSubgroupFinset H, ZMod.stdAddChar (t * x)‖ ≤ Real.sqrt p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let X : Subgroup (MulChar (ZMod p) ℂ) :=
    (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod p) ℂ H).ofDual
  let XF : Finset (MulChar (ZMod p) ℂ) := (Set.toFinite (X : Set (MulChar (ZMod p) ℂ))).toFinset
  have hmemXF : ∀ χ : MulChar (ZMod p) ℂ, χ ∈ XF ↔ χ ∈ X := fun χ ↦ by simp [XF]
  have hXF_pos : (0 : ℝ) < (XF.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, (hmemXF 1).mpr X.one_mem⟩)
  have horth : ∀ x : ZMod p,
      ∑ χ ∈ XF, χ x = if x ∈ mulSubgroupFinset H then (XF.card : ℂ) else 0 := fun x ↦ by
    by_cases hx0 : x = 0
    · subst hx0
      have h0 : (0 : ZMod p) ∉ mulSubgroupFinset H := fun h ↦ by
        rcases mem_mulSubgroupFinset_iff.mp h with ⟨u, _, hu⟩; exact u.ne_zero hu
      simp [h0, MulChar.map_zero]
    · let u : (ZMod p)ˣ := Units.mk0 x hx0
      have hu : (u : ZMod p) = x := Units.val_mk0 hx0
      by_cases huH : u ∈ H
      · have hxH : x ∈ mulSubgroupFinset H := mem_mulSubgroupFinset_iff.mpr ⟨u, huH, hu⟩
        simp only [hxH, ↓reduceIte]
        have hsum1 : ∑ χ ∈ XF, χ x = ∑ _χ ∈ XF, (1 : ℂ) :=
          Finset.sum_congr rfl fun χ hχ ↦ by
            rw [← hu]
            exact MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff.mp ((hmemXF χ).mp hχ) u huH
        rw [hsum1, Finset.sum_const, nsmul_eq_mul, mul_one]
      · have hxH : x ∉ mulSubgroupFinset H := fun h ↦ by
          rcases mem_mulSubgroupFinset_iff.mp h with ⟨v, hvH, hv⟩
          exact huH ((Units.ext (hv.trans hu.symm)) ▸ hvH)
        simp only [hxH, ↓reduceIte]
        have hnot_all : ¬ ∀ χ ∈ X, χ u = 1 := fun hall ↦ huH <| by
          have hmem := MulChar.mem_subgroupOrderIsoSubgroupMulChar_symm_iff.mpr hall
          simpa [X] using hmem
        push Not at hnot_all
        obtain ⟨χ₀, hχ₀X, hχ₀ne⟩ := hnot_all
        have hbij : ∑ χ ∈ XF, (χ₀ * χ) x = ∑ χ ∈ XF, χ x :=
          Finset.sum_bij (fun χ _ ↦ χ₀ * χ)
            (fun χ hχ ↦ (hmemXF _).mpr (X.mul_mem hχ₀X ((hmemXF χ).mp hχ)))
            (fun _ _ _ _ h ↦ mul_left_cancel h)
            (fun χ hχ ↦ ⟨χ₀⁻¹ * χ,
              (hmemXF _).mpr (X.mul_mem (X.inv_mem hχ₀X) ((hmemXF χ).mp hχ)),
              mul_inv_cancel_left χ₀ χ⟩)
            (fun _ _ ↦ rfl)
        have hmul : χ₀ x * ∑ χ ∈ XF, χ x = ∑ χ ∈ XF, χ x := by
          rw [Finset.mul_sum]; simpa [MulChar.mul_apply] using hbij
        exact (mul_eq_zero.mp (by linear_combination hmul : (χ₀ x - 1) * _ = 0)).resolve_left
          (sub_ne_zero.mpr (by simpa [hu] using hχ₀ne))
  have hsum_eq : (XF.card : ℂ) * ∑ x ∈ mulSubgroupFinset H, ZMod.stdAddChar (t * x) =
      ∑ χ ∈ XF, gaussSum χ (ZMod.stdAddChar.mulShift t) := by
    calc (XF.card : ℂ) * ∑ x ∈ mulSubgroupFinset H, ZMod.stdAddChar (t * x)
        = ∑ x ∈ mulSubgroupFinset H, (XF.card : ℂ) * ZMod.stdAddChar (t * x) := Finset.mul_sum ..
      _ = ∑ x : ZMod p,
            (if x ∈ mulSubgroupFinset H then (XF.card : ℂ) else 0) * ZMod.stdAddChar (t * x) := by
          simp_rw [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ x : ZMod p, (∑ χ ∈ XF, χ x) * ZMod.stdAddChar (t * x) :=
          Finset.sum_congr rfl fun x _ ↦ by rw [horth x]
      _ = ∑ χ ∈ XF, ∑ x : ZMod p, χ x * (ZMod.stdAddChar.mulShift t) x := by
          simp_rw [Finset.sum_mul, AddChar.mulShift_apply]; exact Finset.sum_comm
      _ = ∑ χ ∈ XF, gaussSum χ (ZMod.stdAddChar.mulShift t) := rfl
  have hnorm_le : (XF.card : ℝ) * ‖∑ x ∈ mulSubgroupFinset H, ZMod.stdAddChar (t * x)‖ ≤
      (XF.card : ℝ) * Real.sqrt p :=
    calc (XF.card : ℝ) * ‖∑ x ∈ mulSubgroupFinset H, ZMod.stdAddChar (t * x)‖
        = ‖∑ χ ∈ XF, gaussSum χ (ZMod.stdAddChar.mulShift t)‖ := by
          rw [← Complex.norm_natCast XF.card, ← norm_mul, hsum_eq]
      _ ≤ ∑ χ ∈ XF, ‖gaussSum χ (ZMod.stdAddChar.mulShift t)‖ := norm_sum_le ..
      _ ≤ ∑ _χ ∈ XF, Real.sqrt p :=
          Finset.sum_le_sum fun χ _ ↦ norm_gaussSum_mulShift_le hp χ ht
      _ = (XF.card : ℝ) * Real.sqrt p := by rw [Finset.sum_const, nsmul_eq_mul]
  exact le_of_mul_le_mul_left hnorm_le hXF_pos

/-! ### 3. Ternary representation estimate and binary sumset complement bound -/

private lemma sum_stdAddChar_mul {p : ℕ} [NeZero p] (b : ZMod p) :
    ∑ x : ZMod p, ZMod.stdAddChar (x * b) = if b = 0 then (p : ℂ) else 0 := by
  simpa [ZMod.card] using AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar p)

private lemma norm_stdAddChar {p : ℕ} [NeZero p] (x : ZMod p) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

private lemma stdAddChar_neg {p : ℕ} [NeZero p] (x : ZMod p) :
    ZMod.stdAddChar (-x) = star (ZMod.stdAddChar x) := by
  have h1 : ZMod.stdAddChar (-x) * ZMod.stdAddChar x = 1 := by
    rw [← ZMod.stdAddChar.map_add_eq_mul, neg_add_cancel, ZMod.stdAddChar.map_zero_eq_one]
  have h2 : star (ZMod.stdAddChar x) * ZMod.stdAddChar x = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_stdAddChar]
    norm_num
  have hne : ZMod.stdAddChar x ≠ 0 := fun h0 ↦ by simpa [h0] using norm_stdAddChar x
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

private lemma prod_stdAddChar {p : ℕ} {ι : Type*} [NeZero p] (s : Finset ι) (g : ι → ZMod p) :
    ∏ i ∈ s, ZMod.stdAddChar (g i) = ZMod.stdAddChar (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ZMod.stdAddChar.map_add_eq_mul, ih]

private lemma zmodRepCount_mul_eq_fourier_sum {p k : ℕ} [NeZero p]
    (A : Fin k → Finset (ZMod p)) (x : ZMod p) :
    (p : ℂ) * (zmodRepCount A x : ℂ) =
      ∑ t : ZMod p,
        (∏ j : Fin k, ∑ y ∈ A j, ZMod.stdAddChar (-(t * y))) * ZMod.stdAddChar (t * x) := by
  have hprod : ∀ t : ZMod p,
      (∏ j : Fin k, ∑ y ∈ A j, ZMod.stdAddChar (-(t * y))) * ZMod.stdAddChar (t * x) =
        ∑ a ∈ Fintype.piFinset A, ZMod.stdAddChar (t * (x - ∑ j, a j)) := fun t ↦ by
    rw [Finset.prod_univ_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [prod_stdAddChar, ← ZMod.stdAddChar.map_add_eq_mul]
    congr 1; rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  simp_rw [hprod]
  rw [Finset.sum_comm]
  simp_rw [sum_stdAddChar_mul, show ∀ a : Fin k → ZMod p, x - ∑ j, a j = 0 ↔ ∑ j, a j = x from
    fun a ↦ by rw [sub_eq_zero, eq_comm]]
  rw [← Finset.sum_filter, Finset.sum_const, zmodRepCount_apply, nsmul_eq_mul, mul_comm]

private lemma sum_norm_expSum_sq {p : ℕ} [NeZero p] (B : Finset (ZMod p)) :
    ∑ t : ZMod p, ‖∑ y ∈ B, ZMod.stdAddChar (-(t * y))‖ ^ 2 = (p : ℝ) * (B.card : ℝ) := by
  apply Complex.ofReal_injective
  have hmul : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, hmul]
  calc ∑ t : ZMod p, (∑ y ∈ B, ZMod.stdAddChar (-(t * y))) *
          star (∑ z ∈ B, ZMod.stdAddChar (-(t * z)))
      = ∑ t : ZMod p, ∑ y ∈ B, ∑ z ∈ B, ZMod.stdAddChar (t * (z - y)) :=
          Finset.sum_congr rfl fun t _ ↦ by
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [← stdAddChar_neg, neg_neg, ← ZMod.stdAddChar.map_add_eq_mul]
            congr 1; ring
    _ = ∑ y ∈ B, ∑ z ∈ B, ∑ t : ZMod p, ZMod.stdAddChar (t * (z - y)) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ y ∈ B, ∑ z ∈ B, (if z - y = 0 then (p : ℂ) else 0) := by simp_rw [sum_stdAddChar_mul]
    _ = (p : ℂ) * (B.card : ℂ) := by simp [sub_eq_zero, mul_comm]

private lemma expSum_unitDilate_norm_le {p : ℕ} [NeZero p] (hp : Nat.Prime p)
    (H : Subgroup (ZMod p)ˣ) (u : (ZMod p)ˣ) {t : ZMod p} (ht : t ≠ 0) :
    ‖∑ y ∈ zmodUnitDilate u (mulSubgroupFinset H), ZMod.stdAddChar (-(t * y))‖ ≤ Real.sqrt p := by
  have hfreq : -(t * (u : ZMod p)) ≠ 0 :=
    neg_ne_zero.mpr ((Units.mul_left_eq_zero u).not.mpr ht)
  have hsum : ∑ y ∈ zmodUnitDilate u (mulSubgroupFinset H), ZMod.stdAddChar (-(t * y)) =
      ∑ x ∈ mulSubgroupFinset H, ZMod.stdAddChar ((-(t * (u : ZMod p))) * x) := by
    rw [zmodUnitDilate_def, Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change ZMod.stdAddChar (-(t * ((u : ZMod p) * x))) = _; congr 1; ring
  rw [hsum]
  exact mulSubgroup_charSum_bound hp H hfreq

private lemma natCard_mulSubgroup_pos {p : ℕ} [NeZero p] (H : Subgroup (ZMod p)ˣ) :
    0 < Nat.card H := by
  rw [← card_mulSubgroupFinset]
  exact Finset.card_pos.mpr ⟨1, mem_mulSubgroupFinset_iff.mpr ⟨1, H.one_mem, rfl⟩⟩

/-- **Ternary representation bound for multiplicative subgroups (`intro.tex:234`)**: for prime `p`,
a subgroup `H ≤ (ZMod p)ˣ`, and dilates `a : Fin 3 → (ZMod p)ˣ`,
`|r_{a_0 H + a_1 H + a_2 H}(x) - |H| ^ 3 / p| ≤ √p * |H|`. -/
theorem mulSubgroup_ternary_repCount_sub_le {p : ℕ} [NeZero p] (hp : Nat.Prime p)
    (H : Subgroup (ZMod p)ˣ) (a : Fin 3 → (ZMod p)ˣ) (x : ZMod p) :
    |(zmodRepCount (fun j ↦ zmodUnitDilate (a j) (mulSubgroupFinset H)) x : ℝ) -
      (Nat.card H : ℝ) ^ 3 / (p : ℝ)| ≤ Real.sqrt p * (Nat.card H : ℝ) := by
  let A : Fin 3 → Finset (ZMod p) := fun j ↦ zmodUnitDilate (a j) (mulSubgroupFinset H)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hcardA : ∀ j : Fin 3, (A j).card = Nat.card H := fun j ↦ by simp [A]
  have hf_zero : (∏ j : Fin 3, ∑ y ∈ A j, ZMod.stdAddChar (-(0 * y))) * ZMod.stdAddChar (0 * x) =
      (Nat.card H : ℂ) ^ 3 := by simp [hcardA]
  have hrep := zmodRepCount_mul_eq_fourier_sum A x
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), hf_zero] at hrep
  have hdiff : (p : ℂ) * ((zmodRepCount A x : ℂ) - (Nat.card H : ℂ) ^ 3 / (p : ℂ)) =
      ∑ t ∈ Finset.univ.erase (0 : ZMod p),
        (∏ j : Fin 3, ∑ y ∈ A j, ZMod.stdAddChar (-(t * y))) * ZMod.stdAddChar (t * x) := by
    rw [mul_sub, mul_div_cancel₀ _ (by exact_mod_cast hp_pos.ne'), hrep, add_sub_cancel_left]
  have hnorm_diff : (p : ℝ) * |(zmodRepCount A x : ℝ) - (Nat.card H : ℝ) ^ 3 / (p : ℝ)| =
      ‖∑ t ∈ Finset.univ.erase (0 : ZMod p),
        (∏ j : Fin 3, ∑ y ∈ A j, ZMod.stdAddChar (-(t * y))) * ZMod.stdAddChar (t * x)‖ := by
    rw [← hdiff, norm_mul, Complex.norm_natCast]; congr 1
    rw [← Real.norm_eq_abs, ← Complex.norm_real]; push_cast; rfl
  let S : Fin 3 → ZMod p → ℝ := fun j t ↦ ‖∑ y ∈ A j, ZMod.stdAddChar (-(t * y))‖
  have hbound : ‖∑ t ∈ Finset.univ.erase (0 : ZMod p),
        (∏ j : Fin 3, ∑ y ∈ A j, ZMod.stdAddChar (-(t * y))) * ZMod.stdAddChar (t * x)‖ ≤
      (p : ℝ) * (Real.sqrt p * (Nat.card H : ℝ)) :=
    calc ‖∑ t ∈ Finset.univ.erase (0 : ZMod p),
            (∏ j : Fin 3, ∑ y ∈ A j, ZMod.stdAddChar (-(t * y))) * ZMod.stdAddChar (t * x)‖
        ≤ ∑ t ∈ Finset.univ.erase (0 : ZMod p), S 0 t * (S 1 t * S 2 t) :=
          (norm_sum_le ..).trans_eq (Finset.sum_congr rfl fun t _ ↦ by
            rw [norm_mul, norm_stdAddChar, mul_one, norm_prod, Fin.prod_univ_three]
            dsimp [S]; ring)
      _ ≤ ∑ t ∈ Finset.univ.erase (0 : ZMod p), Real.sqrt p * (S 1 t * S 2 t) :=
          Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right
            (expSum_unitDilate_norm_le hp H (a 0) (Finset.ne_of_mem_erase ht)) (by positivity)
      _ ≤ Real.sqrt p * ∑ t : ZMod p, S 1 t * S 2 t := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset _ _) fun _ _ _ ↦ by positivity) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt p * ∑ t : ZMod p, (S 1 t ^ 2 + S 2 t ^ 2) / 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ by
            nlinarith [sq_nonneg (S 1 t - S 2 t)]) (Real.sqrt_nonneg _)
      _ = (p : ℝ) * (Real.sqrt p * (Nat.card H : ℝ)) := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
          simp only [S]
          rw [sum_norm_expSum_sq (A 1), sum_norm_expSum_sq (A 2), hcardA 1, hcardA 2]; ring
  rw [← hnorm_diff] at hbound
  exact le_of_mul_le_mul_left hbound hp_pos

private lemma sum_zmodRepCount_eq_prod_card {p k : ℕ} [NeZero p]
    (A : Fin k → Finset (ZMod p)) :
    ∑ x : ZMod p, zmodRepCount A x = ∏ j : Fin k, (A j).card := by
  simp only [zmodRepCount_apply]
  rw [Finset.sum_card_fiberwise_eq_card_filter,
    Finset.filter_true_of_mem (fun _ _ ↦ Finset.mem_univ _), Fintype.card_piFinset]

private lemma sum_zmodRepCount_sq_eq {p k : ℕ} [NeZero p] (hp : Nat.Prime p)
    (A : Fin k → Finset (ZMod p)) :
    ∑ x : ZMod p, (zmodRepCount A x : ℝ) ^ 2 =
      (p : ℝ)⁻¹ * ∑ t : ZMod p, ∏ j : Fin k, ‖∑ y ∈ A j, ZMod.stdAddChar (-(t * y))‖ ^ 2 := by
  have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp.pos).ne'
  let F : ZMod p → ℂ := fun t ↦ ∏ j : Fin k, ∑ y ∈ A j, ZMod.stdAddChar (-(t * y))
  have hmul : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hc : ((p : ℝ) ^ 2 * ∑ x : ZMod p, (zmodRepCount A x : ℝ) ^ 2 : ℂ) =
      ((p : ℝ) * ∑ t : ZMod p, ‖F t‖ ^ 2 : ℂ) := by
    have hL : ((p : ℝ) ^ 2 * ∑ x : ZMod p, (zmodRepCount A x : ℝ) ^ 2 : ℂ) =
        ∑ x : ZMod p, ((p : ℂ) * (zmodRepCount A x : ℂ)) *
          star ((p : ℂ) * (zmodRepCount A x : ℂ)) := by
      push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by simp; ring
    have hR : ((p : ℝ) * ∑ t : ZMod p, ‖F t‖ ^ 2 : ℂ) =
        (p : ℂ) * ∑ t : ZMod p, F t * star (F t) := by
      push_cast
      exact congrArg ((p : ℂ) * ·) (Finset.sum_congr rfl fun t _ ↦ by
        rw [← Complex.ofReal_pow, hmul (F t)])
    rw [hL, hR]; simp_rw [zmodRepCount_mul_eq_fourier_sum A]
    calc ∑ x : ZMod p, (∑ t : ZMod p, F t * ZMod.stdAddChar (t * x)) *
            star (∑ s : ZMod p, F s * ZMod.stdAddChar (s * x))
        = ∑ x : ZMod p, ∑ t : ZMod p, ∑ s : ZMod p,
            F t * star (F s) * ZMod.stdAddChar (x * (t - s)) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [star_mul', ← stdAddChar_neg]
            calc F t * ZMod.stdAddChar (t * x) * (star (F s) * ZMod.stdAddChar (-(s * x)))
                = F t * star (F s) * (ZMod.stdAddChar (t * x) * ZMod.stdAddChar (-(s * x))) := by
                  ring
              _ = F t * star (F s) * ZMod.stdAddChar (x * (t - s)) := by
                  rw [← ZMod.stdAddChar.map_add_eq_mul]; congr 2; ring
      _ = ∑ t : ZMod p, ∑ s : ZMod p,
            F t * star (F s) * ∑ x : ZMod p, ZMod.stdAddChar (x * (t - s)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ ↦
            Finset.sum_comm.trans (Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum ..).symm)
      _ = (p : ℂ) * ∑ t : ZMod p, F t * star (F t) := by
          simp_rw [sum_stdAddChar_mul]; simp [sub_eq_zero, ← Finset.mul_sum, mul_comm]
  have hreal : (p : ℝ) ^ 2 * ∑ x : ZMod p, (zmodRepCount A x : ℝ) ^ 2 =
      (p : ℝ) * ∑ t : ZMod p, ∏ j : Fin k, ‖∑ y ∈ A j, ZMod.stdAddChar (-(t * y))‖ ^ 2 := by
    have hc' : (((p : ℝ) ^ 2 * ∑ x : ZMod p, (zmodRepCount A x : ℝ) ^ 2 : ℝ) : ℂ) =
        (((p : ℝ) * ∑ t : ZMod p, ‖F t‖ ^ 2 : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using hc
    simpa only [F, norm_prod, Finset.prod_pow] using Complex.ofReal_injective hc'
  calc ∑ x : ZMod p, (zmodRepCount A x : ℝ) ^ 2
      = ((p : ℝ) ^ 2)⁻¹ * ((p : ℝ) ^ 2 * ∑ x : ZMod p, (zmodRepCount A x : ℝ) ^ 2) := by
        field_simp [hp_ne]
    _ = (p : ℝ)⁻¹ * ∑ t : ZMod p,
          ∏ j : Fin k, ‖∑ y ∈ A j, ZMod.stdAddChar (-(t * y))‖ ^ 2 := by
        rw [hreal]; field_simp [hp_ne]

/-- **Binary sumset complement upper bound for dilated multiplicative subgroups**:
for prime `p`, a subgroup `H ≤ (ZMod p)ˣ`, and dilates `a : Fin 2 → (ZMod p)ˣ`,
`|𝔽_p \ supp(a_0 H + a_1 H)| ≤ p ^ 3 / |H| ^ 3`. -/
theorem mulSubgroup_card_sdiff_repSupport_le {p : ℕ} [NeZero p] (hp : Nat.Prime p)
    (H : Subgroup (ZMod p)ˣ) (a : Fin 2 → (ZMod p)ˣ) :
    ((Finset.univ \ zmodRepSupport (fun j ↦ zmodUnitDilate (a j) (mulSubgroupFinset H))).card :
      ℝ) ≤ (p : ℝ) ^ 3 / (Nat.card H : ℝ) ^ 3 := by
  let A : Fin 2 → Finset (ZMod p) := fun j ↦ zmodUnitDilate (a j) (mulSubgroupFinset H)
  let S : Finset (ZMod p) := zmodRepSupport A
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hh_pos : (0 : ℝ) < (Nat.card H : ℝ) := Nat.cast_pos.mpr (natCard_mulSubgroup_pos H)
  have hcardA : ∀ j : Fin 2, (A j).card = Nat.card H := fun j ↦ by simp [A]
  have hsum_eq : ∑ x ∈ S, (zmodRepCount A x : ℝ) = (Nat.card H : ℝ) ^ 2 := by
    rw [Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ by
      have hz : zmodRepCount A x = 0 :=
        Nat.eq_zero_of_not_pos fun h ↦ hx (mem_zmodRepSupport_iff.mpr h)
      rw [hz, Nat.cast_zero]]
    exact_mod_cast (sum_zmodRepCount_eq_prod_card A).trans
      (by rw [Fin.prod_univ_two, hcardA 0, hcardA 1, sq])
  have hcs : (Nat.card H : ℝ) ^ 4 ≤
      (S.card : ℝ) * ∑ x : ZMod p, (zmodRepCount A x : ℝ) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun x ↦ (zmodRepCount A x : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsum_eq] at h1
    rw [show ((Nat.card H : ℝ) ^ 2) ^ 2 = (Nat.card H : ℝ) ^ 4 by ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ sq_nonneg _)
      (Nat.cast_nonneg _))
  have hL2 : ∑ x : ZMod p, (zmodRepCount A x : ℝ) ^ 2 ≤
      (Nat.card H : ℝ) ^ 4 / (p : ℝ) + (p : ℝ) * (Nat.card H : ℝ) := by
    rw [sum_zmodRepCount_sq_eq hp A,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), mul_add]
    have ht0 : (p : ℝ)⁻¹ * ∏ j : Fin 2, ‖∑ y ∈ A j, ZMod.stdAddChar (-(0 * y))‖ ^ 2 =
        (Nat.card H : ℝ) ^ 4 / (p : ℝ) := by
      simp only [zero_mul, neg_zero, ZMod.stdAddChar.map_zero_eq_one, Finset.sum_const,
        nsmul_eq_mul, mul_one, Complex.norm_natCast, hcardA, Fin.prod_univ_two, div_eq_inv_mul]
      ring
    have htnz : (p : ℝ)⁻¹ * ∑ t ∈ Finset.univ.erase (0 : ZMod p),
          ∏ j : Fin 2, ‖∑ y ∈ A j, ZMod.stdAddChar (-(t * y))‖ ^ 2 ≤
        (p : ℝ) * (Nat.card H : ℝ) :=
      calc (p : ℝ)⁻¹ * ∑ t ∈ Finset.univ.erase (0 : ZMod p),
              ∏ j : Fin 2, ‖∑ y ∈ A j, ZMod.stdAddChar (-(t * y))‖ ^ 2
          ≤ (p : ℝ)⁻¹ * ∑ t ∈ Finset.univ.erase (0 : ZMod p),
              (p : ℝ) * ‖∑ y ∈ A 1, ZMod.stdAddChar (-(t * y))‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦ by
              rw [Fin.prod_univ_two]
              have hsq0 : ‖∑ y ∈ A 0, ZMod.stdAddChar (-(t * y))‖ ^ 2 ≤ (p : ℝ) :=
                (pow_le_pow_left₀ (norm_nonneg _) (expSum_unitDilate_norm_le hp H (a 0)
                  (Finset.ne_of_mem_erase ht)) 2).trans_eq (Real.sq_sqrt hp_pos.le)
              exact mul_le_mul_of_nonneg_right hsq0 (sq_nonneg _)) (by positivity)
        _ ≤ ∑ t : ZMod p, ‖∑ y ∈ A 1, ZMod.stdAddChar (-(t * y))‖ ^ 2 := by
            rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
              sq_nonneg _
        _ = (p : ℝ) * (Nat.card H : ℝ) := by rw [sum_norm_expSum_sq (A 1), hcardA 1]
    rw [ht0]; exact add_le_add_right htnz _
  have hS_mul : (Nat.card H : ℝ) ^ 4 ≤
      (S.card : ℝ) * ((Nat.card H : ℝ) ^ 4 / (p : ℝ) + (p : ℝ) * (Nat.card H : ℝ)) :=
    hcs.trans (mul_le_mul_of_nonneg_left hL2 (Nat.cast_nonneg _))
  have hsdiff : ((Finset.univ \ S).card : ℝ) = (p : ℝ) - (S.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, ZMod.card,
      Nat.cast_sub (by simpa [ZMod.card] using Finset.card_le_univ S)]
  have hnonneg : (0 : ℝ) ≤ (p : ℝ) - (S.card : ℝ) := by rw [← hsdiff]; exact Nat.cast_nonneg _
  have hkey : ((p : ℝ) - (S.card : ℝ)) * ((Nat.card H : ℝ) ^ 4 / (p : ℝ)) ≤
      (p : ℝ) ^ 2 * (Nat.card H : ℝ) :=
    calc ((p : ℝ) - (S.card : ℝ)) * ((Nat.card H : ℝ) ^ 4 / (p : ℝ))
        ≤ ((p : ℝ) - (S.card : ℝ)) *
            ((Nat.card H : ℝ) ^ 4 / (p : ℝ) + (p : ℝ) * (Nat.card H : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hnonneg
      _ = (Nat.card H : ℝ) ^ 4 + (p : ℝ) ^ 2 * (Nat.card H : ℝ) -
            (S.card : ℝ) * ((Nat.card H : ℝ) ^ 4 / (p : ℝ) + (p : ℝ) * (Nat.card H : ℝ)) := by
          field_simp [hp_pos.ne']
      _ ≤ (p : ℝ) ^ 2 * (Nat.card H : ℝ) := by linarith
  have hdiv := (le_div_iff₀ (show (0 : ℝ) < (Nat.card H : ℝ) ^ 4 / (p : ℝ) by positivity)).mpr hkey
  rw [hsdiff, le_div_iff₀ (pow_pos hh_pos 3)]
  exact (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans_eq
    (by field_simp [hp_pos.ne', hh_pos.ne'])

/-- **Binary sumset complement upper bound (`intro.tex:236`)**: for prime `p` and a multiplicative
subgroup `H ≤ (ZMod p)ˣ`, `|𝔽_p \ (H + H)| ≤ p ^ 3 / |H| ^ 3`. -/
theorem mulSubgroup_card_sdiff_add_le {p : ℕ} [NeZero p] (hp : Nat.Prime p)
    (H : Subgroup (ZMod p)ˣ) :
    ((Finset.univ \ (mulSubgroupFinset H + mulSubgroupFinset H)).card : ℝ) ≤
      (p : ℝ) ^ 3 / (Nat.card H : ℝ) ^ 3 := by
  have hfun : (fun _ : Fin 2 ↦ zmodUnitDilate (1 : (ZMod p)ˣ) (mulSubgroupFinset H)) =
      ![mulSubgroupFinset H, mulSubgroupFinset H] := by
    ext i x; fin_cases i <;> simp
  simpa [hfun, zmodRepSupport_two_eq_add] using
    mulSubgroup_card_sdiff_repSupport_le hp H (fun _ ↦ 1)

/-! ### 4. Joint non-vacuity witness at `p = 7` -/

/-- Joint non-vacuity witness at `p = 7` for `H = ⟨2⟩ ≤ (ZMod 7)ˣ` of order `3`: verifies
`Nat.Prime 7`, `1 < Nat.card H = 3 < 6`, positive 3-fold representation count of `0`, positive
2-fold representation count of `3`, and `3 ∈ H + H`. -/
theorem nonvacuity_mulSubgroup :
    let H : Subgroup (ZMod 7)ˣ := Subgroup.zpowers (Units.mkOfMulEqOne 2 4 (by decide))
    Nat.Prime 7 ∧ Nat.card H = 3 ∧ 1 < Nat.card H ∧ Nat.card H < 6 ∧
      0 < zmodRepCount
        (fun _ : Fin 3 ↦ zmodUnitDilate (1 : (ZMod 7)ˣ) (mulSubgroupFinset H)) 0 ∧
      0 < zmodRepCount
        (fun _ : Fin 2 ↦ zmodUnitDilate (1 : (ZMod 7)ˣ) (mulSubgroupFinset H)) 3 ∧
      (3 : ZMod 7) ∈ mulSubgroupFinset H + mulSubgroupFinset H := by
  dsimp only
  let u : (ZMod 7)ˣ := Units.mkOfMulEqOne 2 4 (by decide)
  have hu1 : u ≠ 1 := fun h ↦ absurd (congrArg Units.val h) (by decide)
  have hu3 : u ^ 3 = 1 := by ext; change (2 : ZMod 7) ^ 3 = 1; decide
  have hcard : Nat.card (Subgroup.zpowers u) = 3 := by
    rw [Nat.card_zpowers, orderOf_eq_prime hu3 hu1]
  have h1 : (1 : ZMod 7) ∈ mulSubgroupFinset (Subgroup.zpowers u) :=
    mem_mulSubgroupFinset_iff.mpr ⟨1, (Subgroup.zpowers u).one_mem, rfl⟩
  have h2 : (2 : ZMod 7) ∈ mulSubgroupFinset (Subgroup.zpowers u) :=
    mem_mulSubgroupFinset_iff.mpr ⟨u, Subgroup.mem_zpowers u, rfl⟩
  have h4 : (4 : ZMod 7) ∈ mulSubgroupFinset (Subgroup.zpowers u) :=
    mem_mulSubgroupFinset_iff.mpr ⟨u ^ 2, Subgroup.pow_mem _ (Subgroup.mem_zpowers u) 2,
      by change (2 : ZMod 7) ^ 2 = 4; decide⟩
  have hdil : zmodUnitDilate (1 : (ZMod 7)ˣ) (mulSubgroupFinset (Subgroup.zpowers u)) =
      mulSubgroupFinset (Subgroup.zpowers u) := by ext y; simp
  have h3fold : 0 < zmodRepCount
      (fun _ : Fin 3 ↦ zmodUnitDilate (1 : (ZMod 7)ˣ)
        (mulSubgroupFinset (Subgroup.zpowers u))) 0 := by
    rw [zmodRepCount_apply, Finset.card_pos]
    refine ⟨![(1 : ZMod 7), 2, 4], Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ by
      rw [hdil]; fin_cases i <;> assumption, by rw [Fin.sum_univ_three]; decide⟩⟩
  have h2fold : 0 < zmodRepCount
      (fun _ : Fin 2 ↦ zmodUnitDilate (1 : (ZMod 7)ˣ)
        (mulSubgroupFinset (Subgroup.zpowers u))) 3 := by
    rw [zmodRepCount_apply, Finset.card_pos]
    refine ⟨![(1 : ZMod 7), 2], Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ by
      rw [hdil]; fin_cases i <;> assumption, by rw [Fin.sum_univ_two]; decide⟩⟩
  exact ⟨by decide, hcard, by rw [hcard]; omega, by rw [hcard]; omega, h3fold, h2fold,
    Finset.mem_add.mpr ⟨1, h1, 2, h2, by decide⟩⟩

end Papers.arxiv_2609_08056
