module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haocong Chen, Jiacheng An, Fengling Li,
   "Coloring-allowed Invariants and the 4-phases Functions of Knotoids", arXiv:2606.10362 (v1),
   https://arxiv.org/abs/2606.10362. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10362.PlanarKnotoid
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Rat.Defs

/-!
# Cheng Colorings, Crossing Coloring Numbers, and Zero-Height Vanishing

This module formalizes Section 3 (first half) of Chen–An–Li (`arXiv:2606.10362v1`):

* Cheng colorings `IsChengColoring`, existence and uniqueness up to an additive constant, and the
  well-defined crossing coloring number `coloringNumber D c` (`u(c)`).
* **Proposition 3.1** (`coloringNumber_eq_degree_mul_sign`): `u(c) = d(c) * sgn(c)`.
* **Proposition 3.2** (`sum_coloringNumber_eq_zero`): `∑ c, u(c) = 0`.
* **Lemma 3.2** (`coloringNumber_reverse`, `coloringNumber_verticalMirror`): behavior of `u(c)`
  under inversion `-D` and vertical mirror `D*`, plus crossing-change and product laws.
* **Lemma 3.3** (`coloringNumber_eq_zero_of_isZeroHeight`): every zero-height planar knotoid
  diagram has `u(c) = 0` for all crossings `c`.
-/

public section

namespace Papers.arxiv_2606_10362

open scoped BigOperators
open TauCeti TauCeti.BasedOrientedGaussCode KnotTheory.GaussCode

variable {n m : ℕ}

theorem overVisit_eq_of_visit_of_over {D : BasedOrientedGaussCode n} {i : Fin (2 * n)} {c : Fin n}
    (hv : D.visit i = c) (ho : D.over i = true) : D.overVisit c = i := by
  apply D.visitDataEquiv.injective
  simp [BasedOrientedGaussCode.visitDataEquiv_apply, hv, ho]

theorem underVisit_eq_of_visit_of_not_over {D : BasedOrientedGaussCode n} {i : Fin (2 * n)}
    {c : Fin n} (hv : D.visit i = c) (ho : D.over i = false) : D.underVisit c = i := by
  apply D.visitDataEquiv.injective
  simp [BasedOrientedGaussCode.visitDataEquiv_apply, hv, ho]

/-! ### Cheng Colorings and Crossing Coloring Numbers -/

section ChengColoring

/-- The local Cheng coloring increment at visit `i` of a knotoid diagram `D` (Figure 7 & Figure 10):
passing over a crossing of sign `ε` changes the coloring by `-ε`; passing under changes it by
`+ε`. -/
@[expose] def chengStep (D : BasedOrientedGaussCode n) (i : Fin (2 * n)) : ℤ :=
  if D.over i then -((D.sign (D.visit i) : ℤˣ) : ℤ) else ((D.sign (D.visit i) : ℤˣ) : ℤ)

theorem chengStep_def (D : BasedOrientedGaussCode n) (i : Fin (2 * n)) :
    chengStep D i =
      if D.over i then -((D.sign (D.visit i) : ℤˣ) : ℤ) else ((D.sign (D.visit i) : ℤˣ) : ℤ) := by
  rfl

/-- A Cheng coloring `φ` assigns an integer to each of the `2n + 1` arcs of `D` (from the leg arc
`0` to the head arc `2n`) obeying the crossing increment rule `φ(i + 1) = φ(i) + chengStep D i`. -/
@[expose] def IsChengColoring (D : BasedOrientedGaussCode n) (φ : Fin (2 * n + 1) → ℤ) : Prop :=
  ∀ i : Fin (2 * n), φ i.succ = φ i.castSucc + chengStep D i

theorem isChengColoring_def (D : BasedOrientedGaussCode n) (φ : Fin (2 * n + 1) → ℤ) :
    IsChengColoring D φ ↔ ∀ i : Fin (2 * n), φ i.succ = φ i.castSucc + chengStep D i := by
  rfl

/-- The canonical Cheng coloring normalized by `φ(0) = 0`. -/
@[expose] def canonicalChengColoring (D : BasedOrientedGaussCode n) (k : Fin (2 * n + 1)) : ℤ :=
  ∑ i : Fin (2 * n), if i.val < k.val then chengStep D i else 0

theorem canonicalChengColoring_zero (D : BasedOrientedGaussCode n) :
    canonicalChengColoring D 0 = 0 := by
  simp [canonicalChengColoring]

theorem isChengColoring_canonicalChengColoring (D : BasedOrientedGaussCode n) :
    IsChengColoring D (canonicalChengColoring D) := by
  intro i
  simp only [canonicalChengColoring, Fin.val_succ, Fin.val_castSucc]
  have hsub : (∑ j : Fin (2 * n), if j.val < i.val + 1 then chengStep D j else 0) -
      (∑ j : Fin (2 * n), if j.val < i.val then chengStep D j else 0) = chengStep D i := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ j : Fin (2 * n),
        (if j.val < i.val + 1 then chengStep D j else 0) -
          (if j.val < i.val then chengStep D j else 0) =
        if j = i then chengStep D i else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji; simp
      · have hv : j.val ≠ i.val := fun h => hji (Fin.ext h)
        by_cases hlt : j.val < i.val
        · have hlt' : j.val < i.val + 1 := by omega
          simp [hlt, hlt', hji]
        · have hlt' : ¬ j.val < i.val + 1 := by omega
          simp [hlt, hlt', hji]
    simp_rw [hpt]
    simp
  omega

theorem exists_isChengColoring (D : BasedOrientedGaussCode n) :
    ∃ φ : Fin (2 * n + 1) → ℤ, IsChengColoring D φ :=
  ⟨canonicalChengColoring D, isChengColoring_canonicalChengColoring D⟩

/-- Every Cheng coloring differs from `canonicalChengColoring D` by the constant `φ 0`. -/
theorem isChengColoring_eq_add_const {D : BasedOrientedGaussCode n} {φ : Fin (2 * n + 1) → ℤ}
    (hφ : IsChengColoring D φ) (k : Fin (2 * n + 1)) :
    φ k = φ 0 + canonicalChengColoring D k := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
    change φ 0 = φ 0 + canonicalChengColoring D 0
    rw [canonicalChengColoring_zero, add_zero]
  | succ k ih =>
    have hk' : k < 2 * n := by omega
    have hstep := hφ ⟨k, hk'⟩
    have hcan := isChengColoring_canonicalChengColoring D ⟨k, hk'⟩
    have hih := ih (by omega)
    change φ ⟨k, by omega⟩ = φ 0 + canonicalChengColoring D ⟨k, by omega⟩ at hih
    change φ ⟨k + 1, hk⟩ = φ ⟨k, by omega⟩ + chengStep D ⟨k, hk'⟩ at hstep
    change canonicalChengColoring D ⟨k + 1, hk⟩ =
      canonicalChengColoring D ⟨k, by omega⟩ + chengStep D ⟨k, hk'⟩ at hcan
    omega

/-- The crossing coloring number `u(c)` computed from a Cheng coloring `φ` (Section 3, Figure 7
and Figure 11):
* if `sgn(c) = +1`, `u(c) = φ(under_in) - φ(over_out)`;
* if `sgn(c) = -1`, `u(c) = φ(over_in) - φ(under_out)`. -/
@[expose] noncomputable def coloringNumberOf
    (D : BasedOrientedGaussCode n) (φ : Fin (2 * n + 1) → ℤ) (c : Fin n) : ℤ :=
  if D.sign c = 1 then
    φ (D.underVisit c).castSucc - φ (D.overVisit c).succ
  else
    φ (D.overVisit c).castSucc - φ (D.underVisit c).succ

theorem coloringNumberOf_def (D : BasedOrientedGaussCode n) (φ : Fin (2 * n + 1) → ℤ)
    (c : Fin n) :
    coloringNumberOf D φ c =
      if D.sign c = 1 then
        φ (D.underVisit c).castSucc - φ (D.overVisit c).succ
      else
        φ (D.overVisit c).castSucc - φ (D.underVisit c).succ := by
  rfl

/-- The canonical crossing coloring number `u(c)` of crossing `c` in `D`. -/
@[expose] noncomputable def coloringNumber (D : BasedOrientedGaussCode n) (c : Fin n) : ℤ :=
  coloringNumberOf D (canonicalChengColoring D) c

theorem coloringNumber_def (D : BasedOrientedGaussCode n) (c : Fin n) :
    coloringNumber D c = coloringNumberOf D (canonicalChengColoring D) c := by
  rfl

/-- `coloringNumberOf D φ c` is independent of the choice of Cheng coloring `φ`. -/
theorem coloringNumberOf_eq_coloringNumber {D : BasedOrientedGaussCode n}
    {φ : Fin (2 * n + 1) → ℤ} (hφ : IsChengColoring D φ) (c : Fin n) :
    coloringNumberOf D φ c = coloringNumber D c := by
  have h1 := isChengColoring_eq_add_const hφ (D.underVisit c).castSucc
  have h2 := isChengColoring_eq_add_const hφ (D.overVisit c).succ
  have h3 := isChengColoring_eq_add_const hφ (D.overVisit c).castSucc
  have h4 := isChengColoring_eq_add_const hφ (D.underVisit c).succ
  simp only [coloringNumber, coloringNumberOf]
  split_ifs <;> linarith

private theorem canonicalChengColoring_sub_eq_sum (D : BasedOrientedGaussCode n)
    {p q : Fin (2 * n)} (hpq : p < q) :
    canonicalChengColoring D q.castSucc - canonicalChengColoring D p.succ =
      ∑ i : Fin (2 * n), if p < i ∧ i < q then chengStep D i else 0 := by
  simp only [canonicalChengColoring, Fin.val_castSucc, Fin.val_succ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpq' : p.val < q.val := hpq
  by_cases h1 : i.val < q.val <;> by_cases h2 : i.val < p.val + 1
  · have hnot : ¬ (p < i ∧ i < q) := by
      rintro ⟨hpi, _⟩
      exact absurd hpi (not_lt.mpr (by omega))
    simp [h1, h2, hnot]
  · have hyes : p < i ∧ i < q := ⟨by change p.val < i.val; omega, h1⟩
    simp [h1, h2, hyes]
  · exfalso; omega
  · have hnot : ¬ (p < i ∧ i < q) := by
      rintro ⟨_, hiq⟩
      exact h1 hiq
    simp [h1, h2, hnot]

private theorem sum_chengStep_interior_eq_intersectionIndex (D : BasedOrientedGaussCode n)
    (c : Fin n) :
    (∑ i : Fin (2 * n), if D.inInterior c i then chengStep D i else 0) =
      D.intersectionIndex c := by
  let f : Fin (2 * n) → ℤ := fun i => if D.inInterior c i then chengStep D i else 0
  have hpart : ∑ i : Fin (2 * n), f i =
      ∑ e : Fin n, (f (D.overVisit e) + f (D.underVisit e)) := by
    rw [← Equiv.sum_comp D.visitDataEquiv.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_bool]
    have ht : D.visitDataEquiv.symm (e, true) = D.overVisit e := by
      apply D.visitDataEquiv.injective
      simp [BasedOrientedGaussCode.visitDataEquiv_apply]
    have hf : D.visitDataEquiv.symm (e, false) = D.underVisit e := by
      apply D.visitDataEquiv.injective
      simp [BasedOrientedGaussCode.visitDataEquiv_apply]
    rw [ht, hf]
  rw [hpart, intersectionIndex_def, leadOutFinset_def, leadInFinset_def,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hec : e = c
  · subst hec
    have hno : ¬ D.inInterior e (D.overVisit e) := by
      intro h
      rw [inInterior_def, D.firstVisit_def e, D.secondVisit_def e] at h
      rcases min_choice (D.overVisit e) (D.underVisit e) with h1 | h1 <;>
        rcases max_choice (D.overVisit e) (D.underVisit e) with h2 | h2 <;> omega
    have hnu : ¬ D.inInterior e (D.underVisit e) := by
      intro h
      rw [inInterior_def, D.firstVisit_def e, D.secondVisit_def e] at h
      rcases min_choice (D.overVisit e) (D.underVisit e) with h1 | h1 <;>
        rcases max_choice (D.overVisit e) (D.underVisit e) with h2 | h2 <;> omega
    simp [f, hno, hnu]
  · have hco : chengStep D (D.overVisit e) = -((D.sign e : ℤˣ) : ℤ) := by
      simp [chengStep]
    have hcu : chengStep D (D.underVisit e) = ((D.sign e : ℤˣ) : ℤ) := by
      simp [chengStep]
    have ho_oe : D.inInterior c (D.overVisit e) ∨ D.inExterior c (D.overVisit e) :=
      D.inInterior_or_inExterior_of_visit_ne (by simp [hec])
    have hu_oe : D.inInterior c (D.underVisit e) ∨ D.inExterior c (D.underVisit e) :=
      D.inInterior_or_inExterior_of_visit_ne (by simp [hec])
    by_cases ho : D.inInterior c (D.overVisit e) <;>
      by_cases hu : D.inInterior c (D.underVisit e)
    · have hno := D.not_inExterior_of_inInterior ho
      have hnu := D.not_inExterior_of_inInterior hu
      simp [f, ho, hu, hco, hcu, pointsOutOfLead_def, pointsIntoLead_def, hno, hnu]
    · have hxu : D.inExterior c (D.underVisit e) := hu_oe.resolve_left hu
      have hno := D.not_inExterior_of_inInterior ho
      simp [f, ho, hu, hco, pointsOutOfLead_def, pointsIntoLead_def, hno, hxu]
    · have hxo : D.inExterior c (D.overVisit e) := ho_oe.resolve_left ho
      have hnu := D.not_inExterior_of_inInterior hu
      simp [f, ho, hu, hcu, pointsOutOfLead_def, pointsIntoLead_def, hxo, hnu]
    · have hxo : D.inExterior c (D.overVisit e) := ho_oe.resolve_left ho
      have hxu : D.inExterior c (D.underVisit e) := hu_oe.resolve_left hu
      simp [f, ho, hu, pointsOutOfLead_def, pointsIntoLead_def, hxo, hxu]

/-- **Proposition 3.1**: for every crossing `c` of a knotoid diagram `D`,
`u(c) = d(c) * sgn(c)`. -/
theorem coloringNumber_eq_degree_mul_sign (D : BasedOrientedGaussCode n) (c : Fin n) :
    coloringNumber D c = D.degree c * ((D.sign c : ℤˣ) : ℤ) := by
  have hS : canonicalChengColoring D (D.secondVisit c).castSucc -
      canonicalChengColoring D (D.firstVisit c).succ = D.intersectionIndex c := by
    rw [canonicalChengColoring_sub_eq_sum D (D.firstVisit_lt_secondVisit c)]
    simpa [inInterior_def] using sum_chengStep_interior_eq_intersectionIndex D c
  have hstep_o := isChengColoring_canonicalChengColoring D (D.overVisit c)
  have hstep_u := isChengColoring_canonicalChengColoring D (D.underVisit c)
  have hco : chengStep D (D.overVisit c) = -((D.sign c : ℤˣ) : ℤ) := by simp [chengStep]
  have hcu : chengStep D (D.underVisit c) = ((D.sign c : ℤˣ) : ℤ) := by simp [chengStep]
  rw [hco] at hstep_o
  rw [hcu] at hstep_u
  rw [D.degree_eq_if_isLeadLeft c]
  rcases Int.units_eq_one_or (D.sign c) with hs | hs <;>
    rcases hl : D.isLeadLeft c with _ | _
  · have hf := D.firstVisit_eq_underVisit_of_not_isLeadLeft hl
    have hsec := D.secondVisit_eq_overVisit_of_not_isLeadLeft hl
    rw [hf, hsec] at hS
    simp only [coloringNumber, coloringNumberOf, hs, ↓reduceIte, Bool.false_eq_true,
      Units.val_one, mul_one] at hstep_o hstep_u ⊢
    omega
  · have hf := D.firstVisit_eq_overVisit_of_isLeadLeft hl
    have hsec := D.secondVisit_eq_underVisit_of_isLeadLeft hl
    rw [hf, hsec] at hS
    simp only [coloringNumber, coloringNumberOf, hs, ↓reduceIte, Units.val_one, mul_one]
    exact hS
  · have hf := D.firstVisit_eq_underVisit_of_not_isLeadLeft hl
    have hsec := D.secondVisit_eq_overVisit_of_not_isLeadLeft hl
    rw [hf, hsec] at hS
    have hne : D.sign c ≠ 1 := by rw [hs]; decide
    simp only [coloringNumber, coloringNumberOf, hne, ↓reduceIte]
    simp only [Bool.false_eq_true, ↓reduceIte, hs, Units.val_neg, Units.val_one, mul_neg,
      mul_one, neg_neg]
    exact hS
  · have hf := D.firstVisit_eq_overVisit_of_isLeadLeft hl
    have hsec := D.secondVisit_eq_underVisit_of_isLeadLeft hl
    rw [hf, hsec] at hS
    have hne : D.sign c ≠ 1 := by rw [hs]; decide
    simp only [coloringNumber, coloringNumberOf, hne, ↓reduceIte]
    simp only [hs, Units.val_neg, Units.val_one, mul_neg, mul_one] at hstep_o hstep_u ⊢
    omega

/-- **Proposition 3.2**: the sum of all crossing coloring numbers vanishes:
`∑ c, u(c) = 0`. -/
theorem sum_coloringNumber_eq_zero (D : BasedOrientedGaussCode n) :
    ∑ c : Fin n, coloringNumber D c = 0 := by
  simp_rw [coloringNumber_eq_degree_mul_sign]
  exact D.sum_degree_mul_sign_eq_zero

end ChengColoring

/-! ### Symmetry, Flip, Relabel, and Product Laws (Lemma 3.2 and Extensions) -/

section Operations

/-- **Lemma 3.2 (inverse)**: `u_{-D}(c) = -u_D(c)`. -/
theorem coloringNumber_reverse (D : BasedOrientedGaussCode n) (c : Fin n) :
    coloringNumber D.reverse c = -coloringNumber D c := by
  rw [coloringNumber_eq_degree_mul_sign, coloringNumber_eq_degree_mul_sign,
    D.degree_reverse, D.sign_reverse]
  ring

/-- **Lemma 3.2 (mirror image)**: `u_{D*}(c) = u_D(c)`. -/
theorem coloringNumber_verticalMirror (D : BasedOrientedGaussCode n) (c : Fin n) :
    coloringNumber D.verticalMirror c = coloringNumber D c := by
  rw [coloringNumber_eq_degree_mul_sign, coloringNumber_eq_degree_mul_sign,
    D.degree_verticalMirror, D.sign_verticalMirror]
  simp

/-- Crossing-change invariance of `u(c)` (used in Theorem 4.4 and Proposition 4.2). -/
theorem coloringNumber_flipCrossing (D : BasedOrientedGaussCode n) (c₀ c : Fin n) :
    coloringNumber (D.flipCrossing c₀) c = coloringNumber D c := by
  rw [coloringNumber_eq_degree_mul_sign, coloringNumber_eq_degree_mul_sign,
    D.degree_flipCrossing, D.sign_flipCrossing]
  by_cases h : c = c₀
  · simp [h]
  · simp [h]

/-- Relabeling invariance of `u(c)`. -/
theorem coloringNumber_relabel (D : BasedOrientedGaussCode n) (e : Equiv.Perm (Fin n))
    (c : Fin n) :
    coloringNumber (D.relabel e) c = coloringNumber D (e.symm c) := by
  rw [coloringNumber_eq_degree_mul_sign, coloringNumber_eq_degree_mul_sign,
    D.chordDegree_relabel]
  simp

/-- Product preservation of `u(c)` on the left factor `D₁` (Proposition 4.1). -/
theorem coloringNumber_append_castAdd (D₁ : BasedOrientedGaussCode n)
    (D₂ : BasedOrientedGaussCode m) (c : Fin n) :
    coloringNumber (D₁.append D₂) (Fin.castAdd m c) = coloringNumber D₁ c := by
  rw [coloringNumber_eq_degree_mul_sign, coloringNumber_eq_degree_mul_sign,
    degree_append_castAdd, sign_append_castAdd]

/-- Product preservation of `u(c)` on the right factor `D₂` (Proposition 4.1). -/
theorem coloringNumber_append_natAdd (D₁ : BasedOrientedGaussCode n)
    (D₂ : BasedOrientedGaussCode m) (d : Fin m) :
    coloringNumber (D₁.append D₂) (Fin.natAdd n d) = coloringNumber D₂ d := by
  rw [coloringNumber_eq_degree_mul_sign, coloringNumber_eq_degree_mul_sign,
    degree_append_natAdd, sign_append_natAdd]

end Operations

/-! ### Lemma 3.3: Vanishing of `u(c)` on Zero-Height Planar Knotoid Diagrams -/

section ZeroHeight

private theorem finRotate_pred_val {N : ℕ} (hN : N ≠ 0) (x : Fin N) :
    ((finRotate N).symm x).val = if x.val = 0 then N - 1 else x.val - 1 := by
  rcases Nat.exists_eq_succ_of_ne_zero hN with ⟨m, rfl⟩
  let y : Fin (m + 1) := (finRotate (m + 1)).symm x
  have hy : finRotate (m + 1) y = x := (finRotate (m + 1)).apply_symm_apply x
  have h1 : y + 1 = x := by rwa [finRotate_apply] at hy
  have hval : (y.val + 1) % (m + 1) = x.val := by
    have := congrArg Fin.val h1
    simpa [Fin.val_add] using this
  have hlt := y.isLt
  have hlt' : (y.val + 1) % (m + 1) = if y.val + 1 < m + 1 then y.val + 1 else 0 := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have : y.val + 1 = m + 1 := by omega
      rw [this, Nat.mod_self]
  change y.val = if x.val = 0 then m + 1 - 1 else x.val - 1
  split_ifs at hlt' ⊢ <;> omega

private theorem edgePair_inHalf_eq_outHalf_prev (D : BasedOrientedGaussCode n)
    (i : Fin (2 * n)) :
    D.toOrientedPDCode.toPDCode.edgePair.val (visitHalfEdgeEquiv n (i, false)) =
      visitHalfEdgeEquiv n ((finRotate (2 * n)).symm i, true) := by
  simp

private theorem edgePair_outHalf_eq_inHalf_next (D : BasedOrientedGaussCode n)
    (i : Fin (2 * n)) :
    D.toOrientedPDCode.toPDCode.edgePair.val (visitHalfEdgeEquiv n (i, true)) =
      visitHalfEdgeEquiv n (finRotate (2 * n) i, false) := by
  simp

private theorem face_edgePair_crossing_eq_face_prev (D : BasedOrientedGaussCode n)
    (c : Fin n) (s : Fin 4) :
    D.toOrientedPDCode.toPDCode.face
        (D.toOrientedPDCode.toPDCode.edgePair.val
          (D.toOrientedPDCode.toPDCode.halfEdge (PDCode.crossingSlotEquiv n (c, s)))) =
      D.toOrientedPDCode.toPDCode.face
        (D.toOrientedPDCode.toPDCode.halfEdge (PDCode.crossingSlotEquiv n (c, s - 1))) := by
  let P := D.toOrientedPDCode.toPDCode
  have hrot : P.crossingRotation (P.halfEdge (PDCode.crossingSlotEquiv n (c, s - 1))) =
      P.halfEdge (PDCode.crossingSlotEquiv n (c, s)) := by
    rw [PDCode.crossingRotation_crossing, PDCode.crossing_apply]
    simp
  have hfp : P.facePerm (P.halfEdge (PDCode.crossingSlotEquiv n (c, s - 1))) =
      P.edgePair.val (P.halfEdge (PDCode.crossingSlotEquiv n (c, s))) := by
    rw [PDCode.facePerm_apply, hrot]
  rw [← hfp, PDCode.face_facePerm]

private theorem exists_alexander_face_potential (hn : 0 < n) (D : BasedOrientedGaussCode n)
    (hZ : IsZeroHeight D) :
    ∃ w : D.toOrientedPDCode.toPDCode.Face → ℚ,
      ∀ i : Fin (2 * n),
        w (D.toOrientedPDCode.toPDCode.face (visitHalfEdgeEquiv n (i, true))) -
          w (D.toOrientedPDCode.toPDCode.face
            (visitHalfEdgeEquiv n (finRotate (2 * n) i, false))) = 1 := by
  let P := D.toOrientedPDCode.toPDCode
  have hconn : P.toPermutationTriple.IsConnected := isConnected_toOrientedPDCode hn D
  have hP : P.IsPlanar := (isZeroHeight_iff_toOrientedPDCode_isPlanar D).mp hZ
  have hFC : P.faceCount = n + 2 := (PDCode.isPlanar_iff_faceCount_eq_of_isConnected hconn).mp hP
  let _ : Fintype P.Face := Fintype.ofFinite P.Face
  have hcardF : Fintype.card P.Face = n + 2 := by
    rw [← Nat.card_eq_fintype_card, PDCode.card_face, hFC]
  -- Coboundary map from faces to directed edges
  let dFace : (P.Face → ℚ) →ₗ[ℚ] (Fin (2 * n) → ℚ) :=
    { toFun := fun w i =>
        w (P.face (visitHalfEdgeEquiv n (i, true))) -
          w (P.face (visitHalfEdgeEquiv n (finRotate (2 * n) i, false)))
      map_add' := fun w₁ w₂ => by ext i; simp; ring
      map_smul' := fun a w => by ext i; simp; ring }
  -- Divergence map from directed edges to crossings
  let dVert : (Fin (2 * n) → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun x c =>
        x (D.overVisit c) + x (D.underVisit c) -
          x ((finRotate (2 * n)).symm (D.overVisit c)) -
          x ((finRotate (2 * n)).symm (D.underVisit c))
      map_add' := fun x₁ x₂ => by ext c; simp; ring
      map_smul' := fun a x => by ext c; simp; ring }
  -- Step 1: `ker dFace` is spanned by the constant-1 function, so `finrank (ker dFace) ≤ 1`.
  have hker_dFace_le : Module.finrank ℚ (LinearMap.ker dFace) ≤ 1 := by
    have hconst : LinearMap.ker dFace ≤ Submodule.span ℚ {(fun _ : P.Face => (1 : ℚ))} := by
      intro w hw
      have hpair : ∀ h : Fin (4 * n), w (P.face (P.edgePair.val h)) = w (P.face h) := by
        intro h
        rcases (visitHalfEdgeEquiv n).surjective h with ⟨⟨i, b⟩, rfl⟩
        cases b
        · have heq := congrFun hw ((finRotate (2 * n)).symm i)
          simp only [dFace, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
            Equiv.apply_symm_apply, sub_eq_zero] at heq
          rw [edgePair_inHalf_eq_outHalf_prev D i]
          exact heq
        · have heq := congrFun hw i
          simp only [dFace, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, sub_eq_zero] at heq
          rw [edgePair_outHalf_eq_inHalf_next D i]
          exact heq.symm
      have hrot : ∀ h : Fin (4 * n), w (P.face (P.crossingRotation h)) = w (P.face h) := by
        intro h
        rw [← hpair (P.crossingRotation h), ← PDCode.facePerm_apply, PDCode.face_facePerm]
      have horb : ∀ h₁ h₂ : Fin (4 * n), w (P.face h₁) = w (P.face h₂) := by
        intro h₁ h₂
        have hpre := hconn.isPretransitive
        rcases hpre.exists_smul_eq h₁ h₂ with ⟨⟨g, hg⟩, rfl⟩
        exact (P.toPermutationTriple.apply_eq_of_mem_monodromyGroup
          (f := fun h => w (P.face h))
          (fun x => by simpa [PDCode.toPermutationTriple_σ0] using hrot x)
          (fun x => by simpa [PDCode.toPermutationTriple_σ1] using hpair x)
          hg h₁).symm
      have h0 : Fin (4 * n) := ⟨0, by omega⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨w (P.face h0), ?_⟩
      ext f
      rcases P.face_surjective f with ⟨h, rfl⟩
      simp [horb h0 h]
    have h1ne : (fun _ : P.Face => (1 : ℚ)) ≠ 0 := by
      intro h0
      have := congrFun h0 (P.face ⟨0, by omega⟩)
      norm_num at this
    calc Module.finrank ℚ (LinearMap.ker dFace)
        ≤ Module.finrank ℚ (Submodule.span ℚ {(fun _ : P.Face => (1 : ℚ))}) :=
          Submodule.finrank_mono hconst
      _ = 1 := finrank_span_singleton h1ne
      _ ≤ 1 := le_rfl
  -- Step 2: `finrank (range dFace) ≥ n + 1`.
  have hrange_dFace_ge : n + 1 ≤ Module.finrank ℚ (LinearMap.range dFace) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker dFace
    rw [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one, hcardF] at hrn
    omega
  -- Step 3: `range dFace ≤ ker dVert`.
  have hcomp : LinearMap.range dFace ≤ LinearMap.ker dVert := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    ext c
    -- Express each of the 4 terms of `dVert (dFace w) c` via the 4 slots of `c`.
    have hslot : ∀ s : Fin 4,
        (if D.crossingOutgoing c s then dFace w (D.crossingVisit c s)
          else -dFace w ((finRotate (2 * n)).symm (D.crossingVisit c s))) =
        w (P.face (P.halfEdge (PDCode.crossingSlotEquiv n (c, s)))) -
          w (P.face (P.halfEdge (PDCode.crossingSlotEquiv n (c, s - 1)))) := by
      intro s
      have hcr : P.halfEdge (PDCode.crossingSlotEquiv n (c, s)) =
          visitHalfEdgeEquiv n (D.crossingVisit c s, D.crossingOutgoing c s) :=
        D.toOrientedPDCode_crossing c s
      have hprev := face_edgePair_crossing_eq_face_prev D c s
      cases ho : D.crossingOutgoing c s
      · simp only [Bool.false_eq_true, ↓reduceIte, dFace, LinearMap.coe_mk, AddHom.coe_mk,
          Equiv.apply_symm_apply]
        have heq1 : P.face (P.halfEdge (PDCode.crossingSlotEquiv n (c, s))) =
            P.face (visitHalfEdgeEquiv n (D.crossingVisit c s, false)) := by
          rw [hcr, ho]
        have heq2 : P.face (P.halfEdge (PDCode.crossingSlotEquiv n (c, s - 1))) =
            P.face (visitHalfEdgeEquiv n
              ((finRotate (2 * n)).symm (D.crossingVisit c s), true)) := by
          rw [← hprev, hcr, ho, edgePair_inHalf_eq_outHalf_prev D]
        rw [heq1, heq2]; ring
      · simp only [↓reduceIte, dFace, LinearMap.coe_mk, AddHom.coe_mk]
        have heq1 : P.face (P.halfEdge (PDCode.crossingSlotEquiv n (c, s))) =
            P.face (visitHalfEdgeEquiv n (D.crossingVisit c s, true)) := by
          rw [hcr, ho]
        have heq2 : P.face (P.halfEdge (PDCode.crossingSlotEquiv n (c, s - 1))) =
            P.face (visitHalfEdgeEquiv n (finRotate (2 * n) (D.crossingVisit c s), false)) := by
          rw [← hprev, hcr, ho, edgePair_outHalf_eq_inHalf_next D]
        rw [heq1, heq2]
    have hsum4 : (∑ s : Fin 4,
        (if D.crossingOutgoing c s then dFace w (D.crossingVisit c s)
          else -dFace w ((finRotate (2 * n)).symm (D.crossingVisit c s)))) = 0 := by
      simp_rw [hslot]
      rw [Fin.sum_univ_four]
      have h0 : (0 : Fin 4) - 1 = 3 := rfl
      have h1 : (1 : Fin 4) - 1 = 0 := rfl
      have h2 : (2 : Fin 4) - 1 = 1 := rfl
      have h3 : (3 : Fin 4) - 1 = 2 := rfl
      rw [h0, h1, h2, h3]
      ring
    -- Identify the 4 terms with `dVert (dFace w) c`.
    have hcv0 : D.crossingVisit c 0 = D.overVisit c :=
      (overVisit_eq_of_visit_of_over (D.visit_crossingVisit c 0)
        (by simp [D.over_crossingVisit])).symm
    have hcv2 : D.crossingVisit c 2 = D.overVisit c :=
      (overVisit_eq_of_visit_of_over (D.visit_crossingVisit c 2)
        (by simp [D.over_crossingVisit])).symm
    have hcv1 : D.crossingVisit c 1 = D.underVisit c :=
      (underVisit_eq_of_visit_of_not_over (D.visit_crossingVisit c 1)
        (by simp [D.over_crossingVisit])).symm
    have hcv3 : D.crossingVisit c 3 = D.underVisit c :=
      (underVisit_eq_of_visit_of_not_over (D.visit_crossingVisit c 3)
        (by simp [D.over_crossingVisit])).symm
    rw [Fin.sum_univ_four] at hsum4
    simp only [hcv0, hcv1, hcv2, hcv3, D.crossingOutgoing_def] at hsum4
    rcases Int.units_eq_one_or (D.sign c) with hs | hs
    · simp only [hs, ↓reduceIte] at hsum4
      have hc0 : (decide ((0 : Fin 4) = 2 ∨ (0 : Fin 4) = 3) = true) = False := by decide
      have hc1 : (decide ((1 : Fin 4) = 2 ∨ (1 : Fin 4) = 3) = true) = False := by decide
      have hc2 : (decide (True ∨ (2 : Fin 4) = 3) = true) = True := by decide
      have hc3 : (decide ((3 : Fin 4) = 2 ∨ True) = true) = True := by decide
      simp only [hc0, hc1, hc2, hc3, ↓reduceIte] at hsum4
      simp only [dVert, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      linarith
    · have hne : D.sign c ≠ 1 := by rw [hs]; decide
      simp only [hne, ↓reduceIte] at hsum4
      have hc0 : (decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 2) = true) = False := by decide
      have hc1 : (decide (True ∨ (1 : Fin 4) = 2) = true) = True := by decide
      have hc2 : (decide ((2 : Fin 4) = 1 ∨ True) = true) = True := by decide
      have hc3 : (decide ((3 : Fin 4) = 1 ∨ (3 : Fin 4) = 2) = true) = False := by decide
      simp only [hc0, hc1, hc2, hc3, ↓reduceIte] at hsum4
      simp only [dVert, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      linarith
  -- Step 4: `range dVert` contains every zero-sum vector, so `finrank (ker dVert) ≤ n + 1`.
  let sumMap : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun y => ∑ c : Fin n, y c
      map_add' := fun y₁ y₂ => Finset.sum_add_distrib
      map_smul' := fun a y => by simp [Finset.mul_sum] }
  have hker_sum_le : LinearMap.ker sumMap ≤ LinearMap.range dVert := by
    intro y hy
    rw [LinearMap.mem_ker] at hy
    -- Edge unit vector `Pi.single i 1` has `dVert = e_{visit i} - e_{visit (finRotate i)}`.
    have hedge : ∀ i : Fin (2 * n),
        dVert (Pi.single i 1) =
          Pi.single (D.visit i) (1 : ℚ) - Pi.single (D.visit (finRotate (2 * n) i)) 1 := by
      intro i
      ext c
      simp only [dVert, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.single_apply]
      have h1 : D.overVisit c = i ↔ D.visit i = c ∧ D.over i = true := by
        constructor
        · rintro rfl; exact ⟨D.visit_overVisit c, D.over_overVisit c⟩
        · rintro ⟨hv, ho⟩; exact overVisit_eq_of_visit_of_over hv ho
      have h2 : D.underVisit c = i ↔ D.visit i = c ∧ D.over i = false := by
        constructor
        · rintro rfl; exact ⟨D.visit_underVisit c, D.over_underVisit c⟩
        · rintro ⟨hv, ho⟩; exact underVisit_eq_of_visit_of_not_over hv ho
      have h3 : (finRotate (2 * n)).symm (D.overVisit c) = i ↔
          D.visit (finRotate (2 * n) i) = c ∧ D.over (finRotate (2 * n) i) = true := by
        rw [Equiv.symm_apply_eq]
        constructor
        · intro h; rw [← h]; exact ⟨D.visit_overVisit c, D.over_overVisit c⟩
        · rintro ⟨hv, ho⟩; exact overVisit_eq_of_visit_of_over hv ho
      have h4 : (finRotate (2 * n)).symm (D.underVisit c) = i ↔
          D.visit (finRotate (2 * n) i) = c ∧ D.over (finRotate (2 * n) i) = false := by
        rw [Equiv.symm_apply_eq]
        constructor
        · intro h; rw [← h]; exact ⟨D.visit_underVisit c, D.over_underVisit c⟩
        · rintro ⟨hv, ho⟩; exact underVisit_eq_of_visit_of_not_over hv ho
      have eq1 : (if D.overVisit c = i then (1 : ℚ) else 0) +
          (if D.underVisit c = i then 1 else 0) = if c = D.visit i then 1 else 0 := by
        by_cases hv : D.visit i = c <;> cases ho : D.over i
        · simp [h1, h2, hv, ho]
        · simp [h1, h2, hv, ho]
        · simp [h1, h2, hv, ho, Ne.symm hv]
        · simp [h1, h2, hv, ho, Ne.symm hv]
      have eq2 : (if (finRotate (2 * n)).symm (D.overVisit c) = i then (1 : ℚ) else 0) +
          (if (finRotate (2 * n)).symm (D.underVisit c) = i then 1 else 0) =
          if c = D.visit (finRotate (2 * n) i) then 1 else 0 := by
        by_cases hv : D.visit (finRotate (2 * n) i) = c <;>
          cases ho : D.over (finRotate (2 * n) i)
        · simp only [h3, h4, hv, ho, Bool.false_eq_true, and_false, and_true, ↓reduceIte, zero_add]
        · simp only [h3, h4, hv, ho, Bool.true_eq_false, and_false, and_true, ↓reduceIte, add_zero]
        · simp only [h3, h4, hv, ho, Ne.symm hv, false_and, ↓reduceIte, add_zero]
        · simp only [h3, h4, hv, ho, Ne.symm hv, false_and, ↓reduceIte, add_zero]
      linarith
    -- Telescope from index `0` to any `k < 2 * n`.
    have hreach : ∀ k : ℕ, (hk : k < 2 * n) →
        Pi.single (D.visit ⟨0, by omega⟩) (1 : ℚ) - Pi.single (D.visit ⟨k, hk⟩) 1 ∈
          LinearMap.range dVert := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [sub_self]
        exact Submodule.zero_mem _
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hstep : Pi.single (D.visit ⟨k, by omega⟩) (1 : ℚ) -
            Pi.single (D.visit ⟨k + 1, hk⟩) 1 ∈ LinearMap.range dVert := by
          refine ⟨Pi.single ⟨k, by omega⟩ 1, ?_⟩
          rw [hedge ⟨k, by omega⟩]
          have hrot : finRotate (2 * n) ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
            have hgen : ∀ (N : ℕ) (hN : 0 < N) (hk' : k + 1 < N),
                finRotate N ⟨k, by omega⟩ = ⟨k + 1, hk'⟩ := by
              intro N hN hk'
              rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN) with ⟨m, rfl⟩
              ext
              rw [finRotate_apply]
              simp only [Fin.val_add, Fin.val_one']
              rw [Nat.add_mod_mod]
              exact Nat.mod_eq_of_lt hk'
            exact hgen (2 * n) (by omega) hk
          rw [hrot]
        have hsum := Submodule.add_mem _ hprev hstep
        simpa using hsum
    have hdiff : ∀ c : Fin n,
        Pi.single (D.visit ⟨0, by omega⟩) (1 : ℚ) - Pi.single c 1 ∈ LinearMap.range dVert := by
      intro c
      have h := hreach (D.overVisit c).val (D.overVisit c).isLt
      simpa [D.visit_overVisit c] using h
    have hy_eq : y = ∑ c : Fin n,
        (-y c) • (Pi.single (D.visit ⟨0, by omega⟩) (1 : ℚ) - Pi.single c 1) := by
      ext d
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul,
        mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
      have h1 : ∑ c : Fin n, (if d = D.visit ⟨0, by omega⟩ then -y c else 0) = 0 := by
        split_ifs
        · simp only [Finset.sum_neg_distrib]
          have hsum0 : ∑ c : Fin n, y c = 0 := hy
          rw [hsum0, neg_zero]
        · simp
      have h2 : ∑ c : Fin n, (if d = c then -y c else 0) = -y d := by
        simp
      linarith
    rw [hy_eq]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (hdiff c)
  have hsum_surj : LinearMap.range sumMap = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro a
    refine ⟨Pi.single ⟨0, hn⟩ a, ?_⟩
    simp [sumMap]
  have hker_sum_rank : Module.finrank ℚ (LinearMap.ker sumMap) = n - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker sumMap
    rw [hsum_surj, finrank_top, Module.finrank_self, Module.finrank_pi_fintype,
      Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      Fintype.card_fin] at hrn
    omega
  have hrange_dVert_ge : n - 1 ≤ Module.finrank ℚ (LinearMap.range dVert) := by
    calc n - 1 = Module.finrank ℚ (LinearMap.ker sumMap) := hker_sum_rank.symm
      _ ≤ Module.finrank ℚ (LinearMap.range dVert) := Submodule.finrank_mono hker_sum_le
  have hker_dVert_le : Module.finrank ℚ (LinearMap.ker dVert) ≤ n + 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker dVert
    rw [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one, Fintype.card_fin] at hrn
    omega
  -- Step 5: `range dFace = ker dVert`, and `1 ∈ ker dVert`.
  have heq_sub : LinearMap.range dFace = LinearMap.ker dVert :=
    Submodule.eq_of_le_of_finrank_le hcomp (by omega)
  have hone_mem : (fun _ : Fin (2 * n) => (1 : ℚ)) ∈ LinearMap.ker dVert := by
    rw [LinearMap.mem_ker]
    ext c
    simp [dVert]
  rw [← heq_sub] at hone_mem
  rcases hone_mem with ⟨w, hw⟩
  exact ⟨w, fun i => congrFun hw i⟩

/-- **Lemma 3.3**: for every zero-height planar knotoid diagram `D` and every crossing `c`,
`u(c) = 0`. -/
theorem coloringNumber_eq_zero_of_isZeroHeight (D : BasedOrientedGaussCode n)
    (hZ : IsZeroHeight D) (c : Fin n) :
    coloringNumber D c = 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 c)
  rcases exists_alexander_face_potential hn D hZ with ⟨w, hw⟩
  let P := D.toOrientedPDCode.toPDCode
  -- Double Alexander arc-sum on each directed edge `i`: `w(left face) + w(right face)`.
  let edgeVal : Fin (2 * n) → ℚ := fun i =>
    w (P.face (visitHalfEdgeEquiv n (i, true))) +
      w (P.face (visitHalfEdgeEquiv n (finRotate (2 * n) i, false)))
  -- Compute the 4 corner face potentials at any crossing `d`.
  have hslot_diff : ∀ (d : Fin n) (s : Fin 4),
      w (P.face (P.halfEdge (PDCode.crossingSlotEquiv n (d, s)))) -
        w (P.face (P.halfEdge (PDCode.crossingSlotEquiv n (d, s - 1)))) =
      if D.crossingOutgoing d s then 1 else -1 := by
    intro d s
    have hcr := D.toOrientedPDCode_crossing d s
    have hprev := face_edgePair_crossing_eq_face_prev D d s
    cases ho : D.crossingOutgoing d s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have heq1 : P.face (P.halfEdge (PDCode.crossingSlotEquiv n (d, s))) =
          P.face (visitHalfEdgeEquiv n (D.crossingVisit d s, false)) := by rw [hcr, ho]
      have heq2 : P.face (P.halfEdge (PDCode.crossingSlotEquiv n (d, s - 1))) =
          P.face (visitHalfEdgeEquiv n ((finRotate (2 * n)).symm (D.crossingVisit d s), true)) := by
        rw [← hprev, hcr, ho, edgePair_inHalf_eq_outHalf_prev D]
      rw [heq1, heq2]
      have hwi := hw ((finRotate (2 * n)).symm (D.crossingVisit d s))
      simp only [Equiv.apply_symm_apply] at hwi
      linarith
    · simp only [↓reduceIte]
      have heq1 : P.face (P.halfEdge (PDCode.crossingSlotEquiv n (d, s))) =
          P.face (visitHalfEdgeEquiv n (D.crossingVisit d s, true)) := by rw [hcr, ho]
      have heq2 : P.face (P.halfEdge (PDCode.crossingSlotEquiv n (d, s - 1))) =
          P.face (visitHalfEdgeEquiv n (finRotate (2 * n) (D.crossingVisit d s), false)) := by
        rw [← hprev, hcr, ho, edgePair_outHalf_eq_inHalf_next D]
      rw [heq1, heq2]
      exact hw (D.crossingVisit d s)
  have hslot_sum : ∀ (d : Fin n) (s : Fin 4),
      w (P.face (P.halfEdge (PDCode.crossingSlotEquiv n (d, s)))) +
        w (P.face (P.halfEdge (PDCode.crossingSlotEquiv n (d, s - 1)))) =
      if D.crossingOutgoing d s then edgeVal (D.crossingVisit d s)
      else edgeVal ((finRotate (2 * n)).symm (D.crossingVisit d s)) := by
    intro d s
    have hcr := D.toOrientedPDCode_crossing d s
    have hprev := face_edgePair_crossing_eq_face_prev D d s
    cases ho : D.crossingOutgoing d s
    · simp only [Bool.false_eq_true, ↓reduceIte, edgeVal, Equiv.apply_symm_apply]
      have heq1 : P.face (P.halfEdge (PDCode.crossingSlotEquiv n (d, s))) =
          P.face (visitHalfEdgeEquiv n (D.crossingVisit d s, false)) := by rw [hcr, ho]
      have heq2 : P.face (P.halfEdge (PDCode.crossingSlotEquiv n (d, s - 1))) =
          P.face (visitHalfEdgeEquiv n ((finRotate (2 * n)).symm (D.crossingVisit d s), true)) := by
        rw [← hprev, hcr, ho, edgePair_inHalf_eq_outHalf_prev D]
      rw [heq1, heq2]; ring
    · simp only [↓reduceIte, edgeVal]
      have heq1 : P.face (P.halfEdge (PDCode.crossingSlotEquiv n (d, s))) =
          P.face (visitHalfEdgeEquiv n (D.crossingVisit d s, true)) := by rw [hcr, ho]
      have heq2 : P.face (P.halfEdge (PDCode.crossingSlotEquiv n (d, s - 1))) =
          P.face (visitHalfEdgeEquiv n (finRotate (2 * n) (D.crossingVisit d s), false)) := by
        rw [← hprev, hcr, ho, edgePair_outHalf_eq_inHalf_next D]
      rw [heq1, heq2]
  -- At every crossing `d`, verify the local Cheng step and local coloring-number vanishing.
  have hcross_props : ∀ d : Fin n,
      (edgeVal (D.overVisit d) - edgeVal ((finRotate (2 * n)).symm (D.overVisit d)) =
        2 * (chengStep D (D.overVisit d) : ℚ)) ∧
      (edgeVal (D.underVisit d) - edgeVal ((finRotate (2 * n)).symm (D.underVisit d)) =
        2 * (chengStep D (D.underVisit d) : ℚ)) ∧
      (if D.sign d = 1 then
        edgeVal ((finRotate (2 * n)).symm (D.underVisit d)) = edgeVal (D.overVisit d)
      else
        edgeVal ((finRotate (2 * n)).symm (D.overVisit d)) = edgeVal (D.underVisit d)) := by
    intro d
    have hd0 := hslot_diff d 0
    have hd1 := hslot_diff d 1
    have hd2 := hslot_diff d 2
    have hd3 := hslot_diff d 3
    have hs0 := hslot_sum d 0
    have hs1 := hslot_sum d 1
    have hs2 := hslot_sum d 2
    have hs3 := hslot_sum d 3
    have hcv0 : D.crossingVisit d 0 = D.overVisit d :=
      (overVisit_eq_of_visit_of_over (D.visit_crossingVisit d 0)
        (by simp [D.over_crossingVisit])).symm
    have hcv2 : D.crossingVisit d 2 = D.overVisit d :=
      (overVisit_eq_of_visit_of_over (D.visit_crossingVisit d 2)
        (by simp [D.over_crossingVisit])).symm
    have hcv1 : D.crossingVisit d 1 = D.underVisit d :=
      (underVisit_eq_of_visit_of_not_over (D.visit_crossingVisit d 1)
        (by simp [D.over_crossingVisit])).symm
    have hcv3 : D.crossingVisit d 3 = D.underVisit d :=
      (underVisit_eq_of_visit_of_not_over (D.visit_crossingVisit d 3)
        (by simp [D.over_crossingVisit])).symm
    simp only [hcv0, hcv1, hcv2, hcv3, D.crossingOutgoing_def] at hd0 hd1 hd2 hd3 hs0 hs1 hs2 hs3
    have hsub0 : (0 : Fin 4) - 1 = 3 := rfl
    have hsub1 : (1 : Fin 4) - 1 = 0 := rfl
    have hsub2 : (2 : Fin 4) - 1 = 1 := rfl
    have hsub3 : (3 : Fin 4) - 1 = 2 := rfl
    rw [hsub0] at hd0 hs0; rw [hsub1] at hd1 hs1; rw [hsub2] at hd2 hs2; rw [hsub3] at hd3 hs3
    rcases Int.units_eq_one_or (D.sign d) with hs | hs
    · have hc0 : (decide ((0 : Fin 4) = 2 ∨ (0 : Fin 4) = 3) = true) = False := by decide
      have hc1 : (decide ((1 : Fin 4) = 2 ∨ (1 : Fin 4) = 3) = true) = False := by decide
      have hc2 : (decide (True ∨ (2 : Fin 4) = 3) = true) = True := by decide
      have hc3 : (decide ((3 : Fin 4) = 2 ∨ True) = true) = True := by decide
      simp only [hs, hc0, hc1, hc2, hc3, ↓reduceIte] at hd0 hd1 hd2 hd3 hs0 hs1 hs2 hs3
      simp only [chengStep, D.over_overVisit, D.over_underVisit, D.visit_overVisit,
        D.visit_underVisit, hs, ↓reduceIte, Bool.false_eq_true, Units.val_one, Int.cast_neg,
        Int.cast_one]
      refine ⟨by linarith, by linarith, by linarith⟩
    · have hne : D.sign d ≠ 1 := by rw [hs]; decide
      have hc0 : (decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 2) = true) = False := by decide
      have hc1 : (decide (True ∨ (1 : Fin 4) = 2) = true) = True := by decide
      have hc2 : (decide ((2 : Fin 4) = 1 ∨ True) = true) = True := by decide
      have hc3 : (decide ((3 : Fin 4) = 1 ∨ (3 : Fin 4) = 2) = true) = False := by decide
      simp only [hne, hc0, hc1, hc2, hc3, ↓reduceIte] at hd0 hd1 hd2 hd3 hs0 hs1 hs2 hs3
      simp only [hne, ↓reduceIte]
      simp only [chengStep, D.over_overVisit, D.over_underVisit, D.visit_overVisit,
        D.visit_underVisit, hs, ↓reduceIte, Bool.false_eq_true, Units.val_neg,
        Units.val_one, neg_neg, Int.cast_neg, Int.cast_one]
      refine ⟨by linarith, by linarith, by linarith⟩
  -- Define arc function `E : Fin (2 * n + 1) → ℚ` from `edgeVal`.
  let E : Fin (2 * n + 1) → ℚ := fun k =>
    if hk : k.val = 0 then edgeVal ⟨2 * n - 1, by omega⟩
    else edgeVal ⟨k.val - 1, by omega⟩
  have hE_succ : ∀ i : Fin (2 * n), E i.succ = edgeVal i := by
    intro i
    simp [E]
  have hE_castSucc : ∀ i : Fin (2 * n), E i.castSucc = edgeVal ((finRotate (2 * n)).symm i) := by
    intro i
    simp only [E, Fin.val_castSucc]
    split_ifs with h0
    · congr 1
      ext
      rw [finRotate_pred_val (by omega)]
      simp [h0]
    · congr 1
      ext
      rw [finRotate_pred_val (by omega)]
      simp [h0]
  have hE_step : ∀ i : Fin (2 * n), E i.succ - E i.castSucc = 2 * (chengStep D i : ℚ) := by
    intro i
    rw [hE_succ, hE_castSucc]
    by_cases ho : D.over i = true
    · have hi : D.overVisit (D.visit i) = i := overVisit_eq_of_visit_of_over rfl ho
      have h := (hcross_props (D.visit i)).1
      rwa [hi] at h
    · have hf : D.over i = false := Bool.eq_false_iff.mpr ho
      have hi : D.underVisit (D.visit i) = i := underVisit_eq_of_visit_of_not_over rfl hf
      have h := (hcross_props (D.visit i)).2.1
      rwa [hi] at h
  have hE_eq : ∀ k : Fin (2 * n + 1), E k = E 0 + 2 * (canonicalChengColoring D k : ℚ) := by
    intro ⟨k, hk⟩
    induction k with
    | zero =>
      change E 0 = E 0 + 2 * (canonicalChengColoring D 0 : ℚ)
      rw [canonicalChengColoring_zero]
      simp
    | succ k ih =>
      have hk' : k < 2 * n := by omega
      have hst := hE_step ⟨k, hk'⟩
      have hcan := isChengColoring_canonicalChengColoring D ⟨k, hk'⟩
      have hih := ih (by omega)
      change E ⟨k, by omega⟩ = E 0 + 2 * (canonicalChengColoring D ⟨k, by omega⟩ : ℚ) at hih
      change E ⟨k + 1, hk⟩ - E ⟨k, by omega⟩ = 2 * (chengStep D ⟨k, hk'⟩ : ℚ) at hst
      change canonicalChengColoring D ⟨k + 1, hk⟩ =
        canonicalChengColoring D ⟨k, by omega⟩ + chengStep D ⟨k, hk'⟩ at hcan
      push_cast [hcan]
      linarith
  have hzeroQ : (2 : ℚ) * (coloringNumber D c : ℚ) = 0 := by
    have hc := (hcross_props c).2.2
    simp only [coloringNumber, coloringNumberOf]
    split_ifs at hc ⊢
    · have h1 := hE_eq (D.underVisit c).castSucc
      have h2 := hE_eq (D.overVisit c).succ
      rw [hE_castSucc] at h1
      rw [hE_succ] at h2
      push_cast
      linarith
    · have h1 := hE_eq (D.overVisit c).castSucc
      have h2 := hE_eq (D.underVisit c).succ
      rw [hE_castSucc] at h1
      rw [hE_succ] at h2
      push_cast
      linarith
  have hq : (coloringNumber D c : ℚ) = 0 := by linarith
  exact Int.cast_eq_zero.mp hq

end ZeroHeight

end Papers.arxiv_2606_10362
