module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Sengoku, Haruki Watanabe, "Absence
   of nontrivial local conserved quantities in a class of $U(1)$-symmetric spin-1 chains",
   arXiv:2608.17548 (v1), https://arxiv.org/abs/2608.17548v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17548.ThreeLocalWitness

import Mathlib.Tactic

/-!
# Three-Local Necessary Equations `(E_1)`--`(E_{11})` and Weight-0 Pairings

This module formalizes the weight-$0$ pairings and the explicit linear equations `(E_1)`--`(E_{11})`
and `(E_1^\dagger)`--`(E_{11}^\dagger)` from Section V and Appendix A of Shunsuke Sengoku and
Haruki Watanabe, *Absence of nontrivial local conserved
quantities in a class of $U(1)$-symmetric spin-1 chains* (`arXiv:2608.17548v1`) under standard
Lean axioms.

## Main declarations

- `fourString_pairing_at`, `qPairings_of_witness`: weight-$0$ pairings and anti-Hermiticity
  relations $q_3 = -q_1^*$ and $q_2^* = -q_2$.
- `coeffC1`, `coeffC2`, `coeffC3`, `polyR`, `eqE`, `eqEdag`, `eqE_eq_zero_of_witness`,
  `eqEdag_eq_zero_of_witness`: equations $E_1$--$E_{11}$ and $E_1^\dagger$--$E_{11}^\dagger$.

## Source correspondence

- `ffspin_abs_v4.tex` (`arXiv:2608.17548v1`), Appendix A:
  - `\label{eq:q-pairings}`, `\label{eq:q3-herm}`:
    `fourString_pairing_at`, `qPairings_of_witness`
  - `\label{eq:Ei-form}`, table & `R_1`--`R_{11}` (`lines 1101-1150`):
    `coeffC1`, `coeffC2`, `coeffC3`, `polyR`, `eqE`, `eqEdag`,
    `eqE_eq_zero_of_witness`, `eqEdag_eq_zero_of_witness`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17548

open QuantumInformation
open scoped Matrix

section Spin1AlgebraEval

private lemma site_ne_one {N : ℕ} (hN : 2 ≤ N) (i : ZMod N) : i ≠ i + 1 := fun h ↦ by
  have := periodicArc_injOn hN i (r₁ := 0) (r₂ := 1) (by omega) (by omega) (by simpa using h)
  omega

private lemma site_ne_two {N : ℕ} (hN : 3 ≤ N) (i : ZMod N) : i ≠ i + 2 := fun h ↦ by
  have := periodicArc_injOn hN i (r₁ := 0) (r₂ := 2) (by omega) (by omega) (by simpa using h)
  omega

private lemma repr_sum_apply {N : ℕ} [NeZero N] {β : Type*} (s : Finset β)
    (f : β → Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) (α : ZMod N → Option Spin1Tag) :
    (piKroneckerBasis spin1Basis).repr (∑ x ∈ s, f x) α =
      ∑ x ∈ s, (piKroneckerBasis spin1Basis).repr (f x) α := by
  change (Finsupp.lapply α (R := ℂ)) ((piKroneckerBasis spin1Basis).repr (∑ x ∈ s, f x)) = _
  rw [map_sum, map_sum]; rfl

private lemma sum_M_lie {β A : Type*} [Ring A] (s : Finset β) (f : β → A) (y : A) :
    ⁅∑ x ∈ s, f x, y⁆ = ∑ x ∈ s, ⁅f x, y⁆ := by
  simp [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma lie_M_sum {β A : Type*} [Ring A] (x : A) (s : Finset β) (f : β → A) :
    ⁅x, ∑ y ∈ s, f y⁆ = ∑ y ∈ s, ⁅x, f y⁆ := by
  simp [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma lie_M_add {α : Type*} [Fintype α] (X Y Z : Matrix α α ℂ) :
    ⁅X, Y + Z⁆ = ⁅X, Y⁆ + ⁅X, Z⁆ := by simp only [Ring.lie_def, mul_add, add_mul]; abel

private lemma smul_M_lie {α : Type*} [Fintype α] (c : ℂ) (X Y : Matrix α α ℂ) :
    ⁅c • X, Y⁆ = c • ⁅X, Y⁆ := by
  simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

private lemma lie_M_smul {α : Type*} [Fintype α] (X : Matrix α α ℂ) (c : ℂ) (Y : Matrix α α ℂ) :
    ⁅X, c • Y⁆ = c • ⁅X, Y⁆ := by
  simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

private def sTagInt : Spin1Tag → Fin 3 → Fin 3 → ℤ
  | .ep1, 0, 1 => 1 | .ep1, 1, 2 => 1 | .e0, 0, 0 => 1 | .e0, 2, 2 => -1
  | .em1, 1, 0 => 1 | .em1, 2, 1 => 1 | .fp2, 0, 2 => 1 | .fp1, 0, 1 => 1 | .fp1, 1, 2 => -1
  | .f0, 0, 0 => 1 | .f0, 1, 1 => -2 | .f0, 2, 2 => 1 | .fm1, 1, 0 => 1 | .fm1, 2, 1 => -1
  | .fm2, 2, 0 => 1 | _, _, _ => 0

private lemma sTagInt_eq (a : Spin1Tag) (i j : Fin 3) :
    spin1TagMatrix a i j = (sTagInt a i j : ℂ) := by
  cases a <;> fin_cases i <;> fin_cases j <;>
    simp [sTagInt, opEp1_def, opE0_def, opEm1_def, opFp2_def, opFp1_def, opF0_def, opFm1_def,
      opFm2_def]

private def mulCoord6 (a b c : Spin1Tag) : ℤ :=
  let m (i j : Fin 3) : ℤ := ∑ k : Fin 3, sTagInt a i k * sTagInt b k j
  match c with
  | .ep1 => 3 * (m 0 1 + m 1 2) | .e0 => 3 * (m 0 0 - m 2 2) | .em1 => 3 * (m 1 0 + m 2 1)
  | .fp2 => 6 * m 0 2 | .fp1 => 3 * (m 0 1 - m 1 2) | .f0 => m 0 0 - 2 * m 1 1 + m 2 2
  | .fm1 => 3 * (m 1 0 - m 2 1) | .fm2 => 6 * m 2 0

private lemma spin1Coord_mul_eq (a b c : Spin1Tag) :
    spin1Coord (spin1TagMatrix a * spin1TagMatrix b) (some c) = (mulCoord6 a b c : ℂ) / 6 := by
  apply eq_div_of_mul_eq (by norm_num); rw [mul_comm]
  cases c <;>
    simp only [mulCoord6, spin1Coord_ep1, spin1Coord_e0, spin1Coord_em1, spin1Coord_fp2,
      spin1Coord_fp1, spin1Coord_f0, spin1Coord_fm1, spin1Coord_fm2, Matrix.mul_apply,
      sTagInt_eq, Fin.sum_univ_three] <;> push_cast <;> ring

private def threeSiteOp {N : ℕ} [NeZero N] (i : ZMod N)
    (A B C : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ :=
  Matrix.subsystemLift i A * Matrix.subsystemLift (i + 1) B * Matrix.subsystemLift (i + 2) C

private lemma threeSiteOp_def' {N : ℕ} [NeZero N] (i : ZMod N)
    (A B C : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix.subsystemLift i A * Matrix.subsystemLift (i + 1) B * Matrix.subsystemLift (i + 2) C =
      threeSiteOp i A B C := rfl

private lemma threeSiteOp_eq_piKronecker {N : ℕ} [NeZero N] (hN : 6 ≤ N) (i : ZMod N)
    (A B C : Matrix (Fin 3) (Fin 3) ℂ) :
    threeSiteOp i A B C = Matrix.piKronecker (fun k ↦
      if k = i then A else if k = i + 1 then B else if k = i + 2 then C else 1) := by
  have h01 := site_ne_one (by omega) i; have h02 := site_ne_two (by omega) i
  have h12 : i + 1 ≠ i + 2 := fun h ↦ h01 (by linear_combination h)
  have hnd : ([i, i + 1, i + 2] : List (ZMod N)).Nodup := by simp [h01, h02, h12]
  have hprod := piKronecker_eq_list_prod_subsystemLift [i, i + 1, i + 2] hnd (fun k ↦
      if k = i then A else if k = i + 1 then B else if k = i + 2 then C else 1)
    (fun k hk ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      simp [hk.1, hk.2.1, hk.2.2])
  rw [← hprod]; simp [threeSiteOp, h01.symm, h02.symm, h12.symm, mul_assoc]

private lemma repr_threeSiteOp {N : ℕ} [NeZero N] (hN : 6 ≤ N) (i : ZMod N)
    (A B C : Matrix (Fin 3) (Fin 3) ℂ) (a b c : Spin1Tag) :
    (piKroneckerBasis spin1Basis).repr (threeSiteOp i A B C) (tripleKey i a b c) =
      spin1Coord A (some a) * spin1Coord B (some b) * spin1Coord C (some c) := by
  have h01 := site_ne_one (by omega) i; have h02 := site_ne_two (by omega) i
  have h12 : i + 1 ≠ i + 2 := fun h ↦ h01 (by linear_combination h)
  rw [threeSiteOp_eq_piKronecker hN, piKroneckerBasis_repr_piKronecker,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr
      ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ _⟩⟩)]
  have hrest : (∏ k ∈ ((Finset.univ.erase i).erase (i + 1)).erase (i + 2),
      spin1Basis.repr (if k = i then A else if k = i + 1 then B
        else if k = i + 2 then C else 1) (tripleKey i a b c k)) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      simp [tripleKey_apply, Finset.ne_of_mem_erase hk,
        Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk),
        Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)),
        ← spin1Basis_none]
  rw [hrest, mul_one, ← mul_assoc]
  simp [tripleKey_apply, h01.symm, h02.symm, h12.symm]

private lemma spin1Coord_tag (x a : Spin1Tag) :
    spin1Coord (spin1TagMatrix x) (some a) = if x = a then 1 else 0 := by
  rw [← spin1Basis_repr_apply, ← spin1Basis_some, Module.Basis.repr_self, Finsupp.single_apply]
  simp

private lemma mem_twoSiteKey_support {N : ℕ} (i : ZMod N) (a b : Spin1Tag) (z : ZMod N) :
    twoSiteKey i a b z ≠ none ↔ z = i ∨ z = i + 1 := by
  rw [twoSiteKey_apply]; split_ifs <;> simp_all

private lemma isStringAt_twoSiteKey {N : ℕ} [NeZero N] (hN : 6 ≤ N) (i : ZMod N) (a b : Spin1Tag) :
    IsStringAt N 2 i (twoSiteKey i a b) := by
  have h01 := site_ne_one (by omega) i
  refine (isStringAt_def ..).mpr ⟨by omega, fun z hz ↦ ?_, by simp [twoSiteKey_apply],
    by simp [twoSiteKey_apply, h01.symm]⟩
  rw [mem_stringSupport_iff, mem_twoSiteKey_support] at hz
  rcases hz with rfl | rfl
  · exact mem_periodicArc_iff.mpr ⟨0, by omega, by simp⟩
  · exact mem_periodicArc_iff.mpr ⟨1, by omega, by simp⟩

private lemma localPartAt_two_expand {N : ℕ} [NeZero N] (hN : 6 ≤ N)
    (X : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) (i : ZMod N) :
    localPartAt spin1Basis 2 i X = ∑ p : Spin1Tag, ∑ q : Spin1Tag,
      qCoeffAt X i p q • bondOp i (i + 1) (spin1TagMatrix p) (spin1TagMatrix q) := by
  have h01 := site_ne_one (by omega) i
  have hbond : ∀ p q : Spin1Tag,
      bondOp i (i + 1) (spin1TagMatrix p) (spin1TagMatrix q) =
        piKroneckerBasis spin1Basis (twoSiteKey i p q) := by
    intro p q; rw [bondOp_def, subsystemLift_eq_piKronecker_update,
      subsystemLift_eq_piKronecker_update, Matrix.piKronecker_mul, piKroneckerBasis_apply]
    congr 1; funext z
    by_cases hz0 : z = i; · subst hz0; simp [twoSiteKey_apply, h01]
    · by_cases hz1 : z = i + 1; · subst hz1; simp [twoSiteKey_apply, h01.symm]
      · simp [twoSiteKey_apply, hz0, hz1, spin1Basis_none]
  have hinj : ∀ {p₁ q₁ p₂ q₂ : Spin1Tag},
      twoSiteKey i p₁ q₁ = twoSiteKey i p₂ q₂ ↔ p₁ = p₂ ∧ q₁ = q₂ := by
    intro p₁ q₁ p₂ q₂; refine ⟨fun h ↦ ⟨?_, ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
    · simpa [twoSiteKey_apply] using congrFun h i
    · simpa [twoSiteKey_apply, h01.symm] using congrFun h (i + 1)
  apply (piKroneckerBasis spin1Basis).repr.injective; ext α; rw [repr_sum_apply]
  simp_rw [repr_sum_apply, map_smul, Finsupp.smul_apply, hbond, Module.Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul]
  by_cases hstr : IsStringAt N 2 i α
  · rw [repr_localPartAt_of_isStringAt _ _ _ _ hstr]
    have hst := (isStringAt_def ..).mp hstr
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hst.2.2.1
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (by simpa using hst.2.2.2)
    have hαeq : α = twoSiteKey i p q := funext fun z ↦ by
      rw [twoSiteKey_apply]
      by_cases hz0 : z = i; · subst hz0; simp [hp]
      · by_cases hz1 : z = i + 1; · subst hz1; simp [h01.symm, hq]
        · have hnone : α z = none := by
            by_contra hne
            obtain ⟨r, hr, hrz⟩ :=
              mem_periodicArc_iff.mp (hst.2.1 ((mem_stringSupport_iff α z).mpr hne))
            rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;>
              simp only [Nat.cast_zero, Nat.cast_one, add_zero] at hrz
            · exact hz0 hrz.symm
            · exact hz1 hrz.symm
          simp [hz0, hz1, hnone]
    subst hαeq
    simp only [hinj, ite_and, mul_ite, mul_one, mul_zero, qCoeffAt_def]
    symm
    rw [Finset.sum_eq_single p (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx])
      (by simp), Finset.sum_eq_single q (fun _ _ hy ↦ by simp [hy]) (by simp)]
    simp
  · rw [repr_localPartAt_of_not_isStringAt _ _ _ _ hstr]
    symm; refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    have hne : twoSiteKey i p q ≠ α := by rintro rfl; exact hstr (isStringAt_twoSiteKey hN i p q)
    simp [hne]

private lemma adj_eq_iff (t c : Spin1Tag) : t.adj = c ↔ t = c.adj :=
  ⟨fun h ↦ by rw [← h, Spin1Tag.adj_adj], fun h ↦ by rw [h, Spin1Tag.adj_adj]⟩

private lemma commX2_repr_eq {N : ℕ} [NeZero N] (hN : 6 ≤ N) (J : U1Couplings)
    (X₂ : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) (i : ZMod N) (a b c : Spin1Tag) :
    (piKroneckerBasis spin1Basis).repr
      (⁅localPartAt spin1Basis 2 i X₂, u1H2 N J (i + 1)⁆ +
        ⁅localPartAt spin1Basis 2 (i + 1) X₂, u1H2 N J i⁆) (tripleKey i a b c) =
      J.coeff c.adj * (∑ q : Spin1Tag, if (spin1CommInt q c.adj).2 = b then
          ((spin1CommInt q c.adj).1 : ℂ) * qCoeffAt X₂ i a q else 0) -
        J.coeff a * (∑ p : Spin1Tag, if (spin1CommInt a.adj p).2 = b then
          ((spin1CommInt a.adj p).1 : ℂ) * qCoeffAt X₂ (i + 1) p c else 0) := by
  have h01 := site_ne_one (by omega) i; have h02 := site_ne_two (by omega) i
  have h12 : i + 1 ≠ i + 2 := fun h ↦ h01 (by linear_combination h)
  have hR : (piKroneckerBasis spin1Basis).repr
      ⁅localPartAt spin1Basis 2 i X₂, u1H2 N J (i + 1)⁆ (tripleKey i a b c) =
      J.coeff c.adj * (∑ q : Spin1Tag, if (spin1CommInt q c.adj).2 = b then
          ((spin1CommInt q c.adj).1 : ℂ) * qCoeffAt X₂ i a q else 0) := by
    rw [localPartAt_two_expand hN X₂ i, u1H2_def, sum_M_lie, repr_sum_apply]
    simp_rw [sum_M_lie, repr_sum_apply, lie_M_sum, repr_sum_apply, smul_M_lie, lie_M_smul,
      map_smul, Finsupp.smul_apply, smul_eq_mul, add_assoc, one_add_one_eq_two,
      commutator_bondOp_right_overlap h01 h12 h02, commutator_spin1TagMatrix,
      Matrix.subsystemLift_smul, mul_smul_comm, smul_mul_assoc, spin1Comm_eq_int, map_smul,
      Finsupp.smul_apply, smul_eq_mul, threeSiteOp_def', repr_threeSiteOp hN, spin1Coord_tag,
      adj_eq_iff]
    rw [Finset.mul_sum, Finset.sum_eq_single a
      (fun p _ hpa ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hpa])
      (by simp)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_eq_single c.adj (fun s _ hsc ↦ by simp [hsc]) (by simp)]
    simp only [↓reduceIte, mul_one]; split_ifs <;> ring
  have hL : (piKroneckerBasis spin1Basis).repr
      ⁅localPartAt spin1Basis 2 (i + 1) X₂, u1H2 N J i⁆ (tripleKey i a b c) =
      -J.coeff a * (∑ p : Spin1Tag, if (spin1CommInt a.adj p).2 = b then
          ((spin1CommInt a.adj p).1 : ℂ) * qCoeffAt X₂ (i + 1) p c else 0) := by
    rw [localPartAt_two_expand hN X₂ (i + 1), u1H2_def, sum_M_lie, repr_sum_apply]
    simp_rw [sum_M_lie, repr_sum_apply, lie_M_sum, repr_sum_apply, smul_M_lie, lie_M_smul,
      map_smul, Finsupp.smul_apply, smul_eq_mul, add_assoc, one_add_one_eq_two,
      commutator_bondOp_left_overlap h01 h12 h02, commutator_spin1TagMatrix,
      Matrix.subsystemLift_smul, mul_smul_comm, smul_mul_assoc, map_neg, Finsupp.neg_apply,
      spin1Comm_eq_int, map_smul, Finsupp.smul_apply, smul_eq_mul, threeSiteOp_def',
      repr_threeSiteOp hN, spin1Coord_tag]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single c (fun q _ hqc ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hqc])
      (by simp), Finset.sum_eq_single a (fun s _ hsa ↦ by simp [hsa]) (by simp)]
    simp only [↓reduceIte, one_mul, mul_one]; split_ifs <;> ring
  rw [map_add, Finsupp.add_apply, hR, hL]; ring

private lemma comm_threeSiteOp_bond0 {N : ℕ} [NeZero N] (hN : 6 ≤ N) (i : ZMod N)
    (A B C P Q : Matrix (Fin 3) (Fin 3) ℂ) :
    ⁅threeSiteOp i A B C, bondOp i (i + 1) P Q⁆ =
      threeSiteOp i (A * P) (B * Q) C - threeSiteOp i (P * A) (Q * B) C := by
  have h01 := site_ne_one (by omega) i; have h02 := site_ne_two (by omega) i
  have h12 : i + 1 ≠ i + 2 := fun h ↦ h01 (by linear_combination h)
  simp only [Ring.lie_def, threeSiteOp, bondOp_def, mul_assoc]
  rw [(Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h02.symm C P).left_comm,
    (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h01.symm B P).left_comm,
    (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h12.symm C Q).eq,
    (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h01.symm Q A).left_comm]
  simp only [← mul_assoc, ← Matrix.subsystemLift_mul]

private lemma comm_threeSiteOp_bond1 {N : ℕ} [NeZero N] (hN : 6 ≤ N) (i : ZMod N)
    (A B C P Q : Matrix (Fin 3) (Fin 3) ℂ) :
    ⁅threeSiteOp i A B C, bondOp (i + 1) (i + 2) P Q⁆ =
      threeSiteOp i A (B * P) (C * Q) - threeSiteOp i A (P * B) (Q * C) := by
  have h01 := site_ne_one (by omega) i; have h02 := site_ne_two (by omega) i
  have h12 : i + 1 ≠ i + 2 := fun h ↦ h01 (by linear_combination h)
  simp only [Ring.lie_def, threeSiteOp, bondOp_def, mul_assoc]
  rw [(Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h12.symm C P).left_comm,
    (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h02 A Q).symm.left_comm,
    (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h12 B Q).symm.left_comm,
    (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h01 A P).symm.left_comm]
  simp only [← mul_assoc, ← Matrix.subsystemLift_mul]

private lemma comm_threeSiteOp_site0 {N : ℕ} [NeZero N] (hN : 6 ≤ N) (i : ZMod N)
    (A B C F : Matrix (Fin 3) (Fin 3) ℂ) :
    ⁅threeSiteOp i A B C, Matrix.subsystemLift (α := fun _ ↦ Fin 3) i F⁆ =
      threeSiteOp i ⁅A, F⁆ B C := by
  have h01 := site_ne_one (by omega) i; have h02 := site_ne_two (by omega) i
  rw [Ring.lie_def, threeSiteOp, threeSiteOp, ← subsystemLift_commutator (α := fun _ ↦ Fin 3),
    Ring.lie_def, sub_mul, sub_mul,
    (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h02.symm C F).right_comm,
    (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h01.symm B F).right_comm,
    mul_assoc (Matrix.subsystemLift (α := fun _ ↦ Fin 3) i F),
    mul_assoc (Matrix.subsystemLift (α := fun _ ↦ Fin 3) i F)]

private lemma comm_threeSiteOp_site1 {N : ℕ} [NeZero N] (hN : 6 ≤ N) (i : ZMod N)
    (A B C F : Matrix (Fin 3) (Fin 3) ℂ) :
    ⁅threeSiteOp i A B C, Matrix.subsystemLift (α := fun _ ↦ Fin 3) (i + 1) F⁆ =
      threeSiteOp i A ⁅B, F⁆ C := by
  have h01 := site_ne_one (by omega) i
  have h12 : i + 1 ≠ i + 2 := fun h ↦ h01 (by linear_combination h)
  rw [Ring.lie_def, threeSiteOp, threeSiteOp, ← subsystemLift_commutator (α := fun _ ↦ Fin 3),
    Ring.lie_def, mul_sub, sub_mul,
    (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h12.symm C F).right_comm,
    ← mul_assoc (Matrix.subsystemLift (α := fun _ ↦ Fin 3) (i + 1) F),
    ← mul_assoc (Matrix.subsystemLift (α := fun _ ↦ Fin 3) (i + 1) F),
    (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h01.symm F A).eq, mul_assoc]
  simp only [mul_assoc]

private lemma comm_threeSiteOp_site2 {N : ℕ} [NeZero N] (hN : 6 ≤ N) (i : ZMod N)
    (A B C F : Matrix (Fin 3) (Fin 3) ℂ) :
    ⁅threeSiteOp i A B C, Matrix.subsystemLift (α := fun _ ↦ Fin 3) (i + 2) F⁆ =
      threeSiteOp i A B ⁅C, F⁆ := by
  have h01 := site_ne_one (by omega) i; have h02 := site_ne_two (by omega) i
  have h12 : i + 1 ≠ i + 2 := fun h ↦ h01 (by linear_combination h)
  simp only [Ring.lie_def, threeSiteOp, mul_assoc]
  rw [(Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h02 A F).symm.left_comm,
    (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 3) h12 B F).symm.left_comm]
  rw [← mul_sub, ← mul_sub, ← Ring.lie_def (Matrix.subsystemLift (α := fun _ ↦ Fin 3) (i + 2) C),
    subsystemLift_commutator (α := fun _ ↦ Fin 3), Ring.lie_def]

private def allTags : List Spin1Tag := [.ep1, .e0, .em1, .fp2, .fp1, .f0, .fm1, .fm2]

private lemma sum_allTags {M : Type*} [AddCommMonoid M] (f : Spin1Tag → M) :
    (∑ a : Spin1Tag, f a) = (allTags.map f).sum := by
  have hu : (Finset.univ : Finset Spin1Tag) =
      {.ep1, .e0, .em1, .fp2, .fp1, .f0, .fm1, .fm2} := rfl
  rw [hu]; simp [allTags]

private def tagToFin9 : Spin1Tag → Fin 9
  | .ep1 => 0 | .e0 => 1 | .em1 => 2 | .fp2 => 3
  | .fp1 => 4 | .f0 => 5 | .fm1 => 6 | .fm2 => 7

private def couplingVar (J : U1Couplings) : Fin 9 → ℂ
  | 0 => J.ep1 | 1 => J.e0 | 2 => J.em1 | 3 => J.fp2
  | 4 => J.fp1 | 5 => J.f0 | 6 => J.fm1 | 7 => J.fm2 | 8 => (J.h : ℂ)

private lemma couplingVar_tag (J : U1Couplings) (a : Spin1Tag) :
    couplingVar J (tagToFin9 a) = J.coeff a := by cases a <;> simp [couplingVar, tagToFin9]

private def sort3 (x y z : Fin 9) : Fin 9 × Fin 9 × Fin 9 :=
  let (x₁, y₁) := if x ≤ y then (x, y) else (y, x)
  if z ≤ x₁ then (z, x₁, y₁) else if z ≤ y₁ then (x₁, z, y₁) else (x₁, y₁, z)

private lemma couplingVar_sort3 (v : Fin 9 → ℂ) (x y z : Fin 9) :
    v (sort3 x y z).1 * v (sort3 x y z).2.1 * v (sort3 x y z).2.2 = v x * v y * v z := by
  dsimp only [sort3]; split_ifs <;> ring

private def evalCubicList : List (ℤ × Fin 9 × Fin 9 × Fin 9) → (Fin 9 → ℂ) → ℂ
  | [], _ => 0
  | t :: ts, v => (t.1 : ℂ) * (v t.2.1 * v t.2.2.1 * v t.2.2.2) + evalCubicList ts v

private lemma evalCubicList_append (L₁ L₂ : List (ℤ × Fin 9 × Fin 9 × Fin 9)) (v : Fin 9 → ℂ) :
    evalCubicList (L₁ ++ L₂) v = evalCubicList L₁ v + evalCubicList L₂ v := by
  induction L₁ with
  | nil => simp [evalCubicList]
  | cons _ _ ih => simp [evalCubicList, ih, add_assoc]

private lemma evalCubicList_map {β : Type*} (L : List β) (g : β → ℤ × Fin 9 × Fin 9 × Fin 9)
    (v : Fin 9 → ℂ) :
    evalCubicList (L.map g) v =
      (L.map fun b ↦ ((g b).1 : ℂ) * (v (g b).2.1 * v (g b).2.2.1 * v (g b).2.2.2)).sum := by
  induction L with | nil => simp [evalCubicList] | cons _ _ ih => simp [evalCubicList, ih]

private lemma evalCubicList_flatMap {β : Type*} (L : List β)
    (g : β → List (ℤ × Fin 9 × Fin 9 × Fin 9)) (v : Fin 9 → ℂ) :
    evalCubicList (L.flatMap g) v = (L.map fun b ↦ evalCubicList (g b) v).sum := by
  induction L with | nil => rfl | cons _ _ ih => simp [evalCubicList_append, ih]

private def ltKey (a b : Fin 9 × Fin 9 × Fin 9) : Bool :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))

private def insertTerm (c : ℤ) (k : Fin 9 × Fin 9 × Fin 9) :
    List (ℤ × Fin 9 × Fin 9 × Fin 9) → List (ℤ × Fin 9 × Fin 9 × Fin 9)
  | [] => if c = 0 then [] else [(c, k)]
  | (c', k') :: rest =>
      if k = k' then if c' + c = 0 then rest else (c' + c, k') :: rest
      else if ltKey k k' then if c = 0 then (c', k') :: rest else (c, k) :: (c', k') :: rest
      else (c', k') :: insertTerm c k rest

private lemma evalCubicList_insertTerm (c : ℤ) (x y z : Fin 9)
    (L : List (ℤ × Fin 9 × Fin 9 × Fin 9)) (v : Fin 9 → ℂ) :
    evalCubicList (insertTerm c (sort3 x y z) L) v =
      (c : ℂ) * (v x * v y * v z) + evalCubicList L v := by
  induction L with
  | nil => dsimp [insertTerm]; split_ifs with hc <;> simp [evalCubicList, hc, couplingVar_sort3]
  | cons hd tl ih =>
    rcases hd with ⟨c', k'⟩; dsimp [insertTerm]; split_ifs with hk hs _ hc
    · have hz : (c' : ℂ) + (c : ℂ) = 0 := by exact_mod_cast hs
      simp only [evalCubicList, ← hk, couplingVar_sort3]
      calc evalCubicList tl v = ((c' : ℂ) + (c : ℂ)) * (v x * v y * v z) + evalCubicList tl v := by
            rw [hz, zero_mul, zero_add]
        _ = _ := by ring
    · simp only [evalCubicList, ← hk, couplingVar_sort3]; push_cast; ring
    · simp [evalCubicList, hc]
    · simp only [evalCubicList, couplingVar_sort3]
    · simp only [evalCubicList, ih]; ring

private def foldTerms : List (ℤ × Fin 9 × Fin 9 × Fin 9) → List (ℤ × Fin 9 × Fin 9 × Fin 9)
  | [] => []
  | t :: ts => insertTerm t.1 (sort3 t.2.1 t.2.2.1 t.2.2.2) (foldTerms ts)

private lemma evalCubicList_foldTerms (L : List (ℤ × Fin 9 × Fin 9 × Fin 9)) (v : Fin 9 → ℂ) :
    evalCubicList (foldTerms L) v = evalCubicList L v := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp only [foldTerms, evalCubicList_insertTerm, ih, evalCubicList]

private lemma evalCubicList_filter_ne_zero (L : List (ℤ × Fin 9 × Fin 9 × Fin 9)) (v : Fin 9 → ℂ) :
    evalCubicList (L.filter fun t ↦ t.1 ≠ 0) v = evalCubicList L v := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter_cons, ne_eq, decide_not] at ih ⊢
    by_cases h : hd.1 = 0 <;> simp [h, evalCubicList, ih]

private def commX3Term1 (a b c s q : Spin1Tag) : ℤ × Fin 9 × Fin 9 × Fin 9 :=
  let cm := spin1CommInt s.adj c.adj
  (cm.1 * (mulCoord6 s q a * mulCoord6 cm.2 q.adj b - mulCoord6 q s a * mulCoord6 q.adj cm.2 b),
    tagToFin9 s, tagToFin9 c.adj, tagToFin9 q)

private def commX3Term2 (a b c t q : Spin1Tag) : ℤ × Fin 9 × Fin 9 × Fin 9 :=
  let cm := spin1CommInt a.adj t
  (cm.1 * (mulCoord6 cm.2 q b * mulCoord6 t.adj q.adj c -
    mulCoord6 q cm.2 b * mulCoord6 q.adj t.adj c), tagToFin9 a, tagToFin9 t, tagToFin9 q)

private def commX3Term3 (a b c s : Spin1Tag) : ℤ × Fin 9 × Fin 9 × Fin 9 :=
  let cm1 := spin1CommInt s.adj c.adj; let cm2 := spin1CommInt s .f0
  (if cm1.2 = b ∧ cm2.2 = a then 36 * cm1.1 * cm2.1 else 0, tagToFin9 s, tagToFin9 c.adj, 8)

private def commX3Term4 (a b c : Spin1Tag) : ℤ × Fin 9 × Fin 9 × Fin 9 :=
  let cm1 := spin1CommInt a.adj c.adj; let cm2 := spin1CommInt cm1.2 .f0
  (if cm2.2 = b then 36 * cm1.1 * cm2.1 else 0, tagToFin9 a, tagToFin9 c.adj, 8)

private def commX3Term5 (a b c t : Spin1Tag) : ℤ × Fin 9 × Fin 9 × Fin 9 :=
  let cm1 := spin1CommInt a.adj t; let cm2 := spin1CommInt t.adj .f0
  (if cm1.2 = b ∧ cm2.2 = c then 36 * cm1.1 * cm2.1 else 0, tagToFin9 a, tagToFin9 t, 8)

private def commX3List (a b c : Spin1Tag) : List (ℤ × Fin 9 × Fin 9 × Fin 9) :=
  ((allTags.flatMap fun s ↦ allTags.map (commX3Term1 a b c s)) ++
   (allTags.flatMap fun t ↦ allTags.map (commX3Term2 a b c t)) ++
   (allTags.map (commX3Term3 a b c)) ++ [commX3Term4 a b c] ++
   (allTags.map (commX3Term5 a b c))).filter fun t ↦ t.1 ≠ 0

private lemma commX3_repr_eq {N : ℕ} [NeZero N] (hN : 6 ≤ N) (J : U1Couplings) (i : ZMod N)
    (a b c : Spin1Tag) :
    (36 : ℂ) * (piKroneckerBasis spin1Basis).repr
      ⁅iteratedDoublingAt (u1H2 N J) 3 i,
        u1H2 N J i + u1H2 N J (i + 1) + u1H1 N J i + u1H1 N J (i + 1) + u1H1 N J (i + 2)⁆
      (tripleKey i a b c) = evalCubicList (foldTerms (commX3List a b c)) (couplingVar J) := by
  have h01 := site_ne_one (by omega) i; have h02 := site_ne_two (by omega) i
  have h12 : i + 1 ≠ i + 2 := fun h ↦ h01 (by linear_combination h)
  have hG3 : iteratedDoublingAt (u1H2 N J) 3 i = ∑ s : Spin1Tag, ∑ t : Spin1Tag,
      (J.coeff s * J.coeff t * ((spin1CommInt s.adj t).1 : ℂ)) • threeSiteOp i
        (spin1TagMatrix s) (spin1TagMatrix (spin1CommInt s.adj t).2) (spin1TagMatrix t.adj) := by
    rw [iteratedDoublingAt_succ _ (by omega) i, iteratedDoublingAt_two]
    simp only [Nat.reduceSub, Nat.cast_one, u1H2_def, sum_M_lie]
    refine Finset.sum_congr rfl fun s _ ↦ by
      rw [lie_M_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [smul_M_lie, lie_M_smul, add_assoc, one_add_one_eq_two,
        commutator_bondOp_right_overlap h01 h12 h02, commutator_spin1TagMatrix,
        spin1Comm_eq_int, Matrix.subsystemLift_smul, mul_smul_comm, smul_mul_assoc,
        smul_smul, smul_smul]
      rfl
  have h1 : (36 : ℂ) * (piKroneckerBasis spin1Basis).repr
      ⁅iteratedDoublingAt (u1H2 N J) 3 i, u1H2 N J i⁆ (tripleKey i a b c) =
      ∑ s, ∑ q, ((commX3Term1 a b c s q).1 : ℂ) * (couplingVar J (commX3Term1 a b c s q).2.1 *
        couplingVar J (commX3Term1 a b c s q).2.2.1 *
        couplingVar J (commX3Term1 a b c s q).2.2.2) := by
    rw [hG3, u1H2_def, sum_M_lie, repr_sum_apply]
    simp_rw [sum_M_lie, repr_sum_apply, lie_M_sum, repr_sum_apply, smul_M_lie, lie_M_smul,
      map_smul, Finsupp.smul_apply, smul_eq_mul, comm_threeSiteOp_bond0 hN, map_sub,
      Finsupp.sub_apply, repr_threeSiteOp hN, spin1Coord_tag, spin1Coord_mul_eq, adj_eq_iff]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single c.adj
      (fun t _ htc ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [htc]) (by simp)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [commX3Term1]
    rw [couplingVar_tag, couplingVar_tag, couplingVar_tag]
    simp only [↓reduceIte, mul_one]; push_cast; ring
  have h2 : (36 : ℂ) * (piKroneckerBasis spin1Basis).repr
      ⁅iteratedDoublingAt (u1H2 N J) 3 i, u1H2 N J (i + 1)⁆ (tripleKey i a b c) =
      ∑ t, ∑ q, ((commX3Term2 a b c t q).1 : ℂ) * (couplingVar J (commX3Term2 a b c t q).2.1 *
        couplingVar J (commX3Term2 a b c t q).2.2.1 *
        couplingVar J (commX3Term2 a b c t q).2.2.2) := by
    rw [hG3, u1H2_def, sum_M_lie, repr_sum_apply]
    simp_rw [sum_M_lie, repr_sum_apply, lie_M_sum, repr_sum_apply, smul_M_lie, lie_M_smul,
      map_smul, Finsupp.smul_apply, smul_eq_mul, add_assoc, one_add_one_eq_two,
      comm_threeSiteOp_bond1 hN, map_sub, Finsupp.sub_apply, repr_threeSiteOp hN, spin1Coord_tag,
      spin1Coord_mul_eq]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_eq_single a
      (fun s _ hsa ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hsa])
      (by simp)]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [commX3Term2]; rw [couplingVar_tag, couplingVar_tag, couplingVar_tag]
    simp only [↓reduceIte, one_mul]; push_cast; ring
  have h3 : (36 : ℂ) * (piKroneckerBasis spin1Basis).repr
      ⁅iteratedDoublingAt (u1H2 N J) 3 i, u1H1 N J i⁆ (tripleKey i a b c) =
      ∑ s, ((commX3Term3 a b c s).1 : ℂ) * (couplingVar J (commX3Term3 a b c s).2.1 *
        couplingVar J (commX3Term3 a b c s).2.2.1 * couplingVar J (commX3Term3 a b c s).2.2.2) := by
    rw [hG3, u1H1_def, lie_M_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, sum_M_lie,
      repr_sum_apply]
    simp_rw [sum_M_lie, repr_sum_apply, smul_M_lie, map_smul, Finsupp.smul_apply, smul_eq_mul,
      comm_threeSiteOp_site0 hN, ← spin1TagMatrix_f0, commutator_spin1TagMatrix,
      spin1Comm_eq_int, threeSiteOp, Matrix.subsystemLift_smul, smul_mul_assoc, map_smul,
      Finsupp.smul_apply, smul_eq_mul, threeSiteOp_def', repr_threeSiteOp hN, spin1Coord_tag,
      adj_eq_iff]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [commX3Term3]; rw [couplingVar_tag, couplingVar_tag, couplingVar]
    by_cases h1 : (spin1CommInt s.adj c.adj).2 = b <;> by_cases h2' : (spin1CommInt s .f0).2 = a <;>
      simp [h1, h2']; ring
  have h4 : (36 : ℂ) * (piKroneckerBasis spin1Basis).repr
      ⁅iteratedDoublingAt (u1H2 N J) 3 i, u1H1 N J (i + 1)⁆ (tripleKey i a b c) =
      ((commX3Term4 a b c).1 : ℂ) * (couplingVar J (commX3Term4 a b c).2.1 *
        couplingVar J (commX3Term4 a b c).2.2.1 * couplingVar J (commX3Term4 a b c).2.2.2) := by
    rw [hG3, u1H1_def, lie_M_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, sum_M_lie,
      repr_sum_apply]
    simp_rw [sum_M_lie, repr_sum_apply, smul_M_lie, map_smul, Finsupp.smul_apply, smul_eq_mul,
      comm_threeSiteOp_site1 hN, ← spin1TagMatrix_f0, commutator_spin1TagMatrix,
      spin1Comm_eq_int, threeSiteOp, Matrix.subsystemLift_smul, mul_smul_comm, smul_mul_assoc,
      map_smul, Finsupp.smul_apply, smul_eq_mul, threeSiteOp_def', repr_threeSiteOp hN,
      spin1Coord_tag, adj_eq_iff]
    rw [Finset.sum_eq_single a (fun s _ hsa ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hsa])
      (by simp), Finset.sum_eq_single c.adj (fun t _ htc ↦ by simp [htc]) (by simp)]
    dsimp only [commX3Term4]; rw [couplingVar_tag, couplingVar_tag, couplingVar]
    by_cases hb : (spin1CommInt (spin1CommInt a.adj c.adj).2 .f0).2 = b <;> simp [hb]; ring
  have h5 : (36 : ℂ) * (piKroneckerBasis spin1Basis).repr
      ⁅iteratedDoublingAt (u1H2 N J) 3 i, u1H1 N J (i + 2)⁆ (tripleKey i a b c) =
      ∑ t, ((commX3Term5 a b c t).1 : ℂ) * (couplingVar J (commX3Term5 a b c t).2.1 *
        couplingVar J (commX3Term5 a b c t).2.2.1 * couplingVar J (commX3Term5 a b c t).2.2.2) := by
    rw [hG3, u1H1_def, lie_M_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, sum_M_lie,
      repr_sum_apply]
    simp_rw [sum_M_lie, repr_sum_apply, smul_M_lie, map_smul, Finsupp.smul_apply, smul_eq_mul,
      comm_threeSiteOp_site2 hN, ← spin1TagMatrix_f0, commutator_spin1TagMatrix,
      spin1Comm_eq_int, threeSiteOp, Matrix.subsystemLift_smul, mul_smul_comm, map_smul,
      Finsupp.smul_apply, smul_eq_mul, threeSiteOp_def', repr_threeSiteOp hN, spin1Coord_tag]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_eq_single a
      (fun s _ hsa ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hsa]) (by simp)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp only [commX3Term5]; rw [couplingVar_tag, couplingVar_tag, couplingVar]
    by_cases h1 : (spin1CommInt a.adj t).2 = b <;> by_cases h2' : (spin1CommInt t.adj .f0).2 = c <;>
      simp [h1, h2']; ring
  simp only [lie_M_add, map_add, Finsupp.add_apply, mul_add]
  rw [h1, h2, h3, h4, h5, evalCubicList_foldTerms, commX3List, evalCubicList_filter_ne_zero]
  simp only [evalCubicList_append, evalCubicList, add_zero]
  simp_rw [evalCubicList_flatMap, evalCubicList_map, ← sum_allTags]

end Spin1AlgebraEval

section PairingsAndEquations

private def rightSumTerms (b c : Spin1Tag) : List (ℤ × Spin1Tag) :=
  (allTags.map fun q ↦
    ((if (spin1CommInt q c.adj).2 = b then (spin1CommInt q c.adj).1 else 0), q)).filter (·.1 ≠ 0)

private def leftSumTerms (a b : Spin1Tag) : List (ℤ × Spin1Tag) :=
  (allTags.map fun p ↦
    ((if (spin1CommInt a.adj p).2 = b then (spin1CommInt a.adj p).1 else 0), p)).filter (·.1 ≠ 0)

private def evalTagList (L : List (ℤ × Spin1Tag)) (f : Spin1Tag → ℂ) : ℂ :=
  (L.map fun t ↦ (t.1 : ℂ) * f t.2).sum

private lemma evalTagList_filter (L : List (ℤ × Spin1Tag)) (f : Spin1Tag → ℂ) :
    evalTagList (L.filter (·.1 ≠ 0)) f = evalTagList L f := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    simp only [evalTagList, List.filter_cons, ne_eq, decide_not] at ih ⊢
    by_cases h : hd.1 = 0 <;> simp [h, ih]

private lemma sum_rightCoeff (b c : Spin1Tag) (f : Spin1Tag → ℂ) :
    (∑ q : Spin1Tag, if (spin1CommInt q c.adj).2 = b then
        ((spin1CommInt q c.adj).1 : ℂ) * f q else 0) =
      evalTagList (rightSumTerms b c) f := by
  rw [rightSumTerms, evalTagList_filter, evalTagList, sum_allTags, List.map_map]
  congr 1; refine List.map_congr_left fun q _ ↦ ?_
  dsimp only [Function.comp_apply]; split_ifs <;> simp

private lemma sum_leftCoeff (a b : Spin1Tag) (f : Spin1Tag → ℂ) :
    (∑ p : Spin1Tag, if (spin1CommInt a.adj p).2 = b then
        ((spin1CommInt a.adj p).1 : ℂ) * f p else 0) =
      evalTagList (leftSumTerms a b) f := by
  rw [leftSumTerms, evalTagList_filter, evalTagList, sum_allTags, List.map_map]
  congr 1; refine List.map_congr_left fun p _ ↦ ?_
  dsimp only [Function.comp_apply]; split_ifs <;> simp

private lemma commX3_pairing_1 : foldTerms (commX3List .ep1 .f0 .em1) = [] := by decide
private lemma commX3_pairing_2 : foldTerms (commX3List .em1 .f0 .ep1) = [] := by decide
private lemma commX3_pairing_34 :
    foldTerms (commX3List .ep1 .fm1 .e0 ++ commX3List .e0 .fp1 .em1) = [] := by decide

private lemma commX2_vanish_step {N : ℕ} [NeZero N] (hN : 6 ≤ N) (J : U1Couplings)
    {Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ} (hQ_len : opLen spin1Basis Q ≤ 3)
    (hQ_proj : strictlyLocalProj spin1Basis 3 Q = iteratedDoublingSum (u1H2 N J) 3)
    (hQ_comm : spin1Len N ⁅Q, u1Hamiltonian N J⁆ ≤ 2) (i : ZMod N) (a b c : Spin1Tag) :
    evalCubicList (foldTerms (commX3List a b c)) (couplingVar J) +
      (36 : ℂ) * (J.coeff c.adj * evalTagList (rightSumTerms b c) (qCoeffAt Q i a) -
        J.coeff a * evalTagList (leftSumTerms a b) (fun p ↦ qCoeffAt Q (i + 1) p c)) = 0 := by
  let X2 := strictlyLocalProj spin1Basis 2 Q
  have hq : ∀ j x y, qCoeffAt X2 j x y = qCoeffAt Q j x y := fun j x y ↦ by
    have hlen := (isStringAt_twoSiteKey hN j x y).stringLen_eq (by omega)
    rw [qCoeffAt_def, qCoeffAt_def]
    exact repr_strictlyLocalProj_of_eq _ _ _ hlen
  have h0 := congrArg ((36 : ℂ) * ·) (threeSite_comm_eq_zero hN J hQ_len hQ_proj hQ_comm i a b c)
  rw [map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, mul_add, mul_add, add_assoc,
    ← mul_add, commX3_repr_eq hN J i a b c, ← Finsupp.add_apply, ← map_add,
    commX2_repr_eq hN J X2 i a b c] at h0
  simpa only [hq, mul_zero, sum_rightCoeff, sum_leftCoeff] using h0

/-- Site-indexed four-string pairing identities (`\label{eq:q-pairings}`, `lines 1071-1076`)
relating the two-site coefficients at sites `i` and `i + 1` for any normalized `3`-local
witness `Q`. -/
theorem fourString_pairing_at {N : ℕ} [NeZero N] (hN : 6 ≤ N) (J : U1Couplings)
    (hep1 : J.ep1 ≠ 0) {Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hQ_len : opLen spin1Basis Q ≤ 3)
    (hQ_proj : strictlyLocalProj spin1Basis 3 Q = iteratedDoublingSum (u1H2 N J) 3)
    (hQ_comm : spin1Len N ⁅Q, u1Hamiltonian N J⁆ ≤ 2) (i : ZMod N) :
    qCoeffAt Q i .ep1 .fm1 = qCoeffAt Q (i + 1) .fp1 .em1 ∧
      qCoeffAt Q i .e0 .f0 = qCoeffAt Q (i + 1) .f0 .e0 ∧
      qCoeffAt Q i .em1 .fp1 = qCoeffAt Q (i + 1) .fm1 .ep1 := by
  have hp1 : qCoeffAt Q i .ep1 .fm1 = qCoeffAt Q (i + 1) .fp1 .em1 := by
    have h := commX2_vanish_step hN J hQ_len hQ_proj hQ_comm i .ep1 .f0 .em1
    have hrt : rightSumTerms .f0 .em1 = [(-1, .fm1)] := by decide
    have hlt : leftSumTerms .ep1 .f0 = [(-1, .fp1)] := by decide
    rw [commX3_pairing_1, evalCubicList, zero_add, hrt, hlt] at h
    simp only [evalTagList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Spin1Tag.adj_em1, U1Couplings.coeff_ep1, Int.cast_neg, Int.cast_one] at h
    have hf : J.ep1 * (qCoeffAt Q (i + 1) .fp1 .em1 - qCoeffAt Q i .ep1 .fm1) = 0 := by
      linear_combination h / 36
    exact ((mul_eq_zero.mp hf).resolve_left hep1 |> sub_eq_zero.mp).symm
  have hp3 : qCoeffAt Q i .em1 .fp1 = qCoeffAt Q (i + 1) .fm1 .ep1 := by
    have h := commX2_vanish_step hN J hQ_len hQ_proj hQ_comm i .em1 .f0 .ep1
    have hrt : rightSumTerms .f0 .ep1 = [(1, .fp1)] := by decide
    have hlt : leftSumTerms .em1 .f0 = [(1, .fm1)] := by decide
    rw [commX3_pairing_2, evalCubicList, zero_add, hrt, hlt] at h
    simp only [evalTagList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Spin1Tag.adj_ep1, U1Couplings.coeff_em1, Int.cast_one] at h
    have hf : star J.ep1 * (qCoeffAt Q i .em1 .fp1 - qCoeffAt Q (i + 1) .fm1 .ep1) = 0 := by
      linear_combination h / 36
    exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (star_ne_zero.mpr hep1))
  have hp2 : qCoeffAt Q i .e0 .f0 = qCoeffAt Q (i + 1) .f0 .e0 := by
    have ha := commX2_vanish_step hN J hQ_len hQ_proj hQ_comm i .ep1 .fm1 .e0
    have hb := commX2_vanish_step hN J hQ_len hQ_proj hQ_comm i .e0 .fp1 .em1
    have hsum : evalCubicList (foldTerms (commX3List .ep1 .fm1 .e0 ++ commX3List .e0 .fp1 .em1))
        (couplingVar J) =
        evalCubicList (foldTerms (commX3List .ep1 .fm1 .e0)) (couplingVar J) +
          evalCubicList (foldTerms (commX3List .e0 .fp1 .em1)) (couplingVar J) := by
      simp only [evalCubicList_foldTerms, evalCubicList_append]
    have hcomb := congrArg₂ (· + ·) ha hb
    have h1r : rightSumTerms .fm1 .e0 = [(1, .fm1)] := by decide
    have h1l : leftSumTerms .ep1 .fm1 = [(3, .f0)] := by decide
    have h2r : rightSumTerms .fp1 .em1 = [(3, .f0)] := by decide
    have h2l : leftSumTerms .e0 .fp1 = [(1, .fp1)] := by decide
    rw [add_zero, h1r, h1l, h2r, h2l] at hcomb
    have hc' : (evalCubicList (foldTerms (commX3List .ep1 .fm1 .e0)) (couplingVar J) +
        evalCubicList (foldTerms (commX3List .e0 .fp1 .em1)) (couplingVar J)) +
        36 * (J.coeff Spin1Tag.e0.adj * evalTagList [(1, .fm1)] (qCoeffAt Q i .ep1) -
          J.coeff .ep1 * evalTagList [(3, .f0)] (fun p ↦ qCoeffAt Q (i + 1) p .e0) +
          (J.coeff Spin1Tag.em1.adj * evalTagList [(3, .f0)] (qCoeffAt Q i .e0) -
            J.coeff .e0 * evalTagList [(1, .fp1)] (fun p ↦ qCoeffAt Q (i + 1) p .em1))) = 0 := by
      linear_combination hcomb
    rw [← hsum, commX3_pairing_34, evalCubicList, zero_add] at hc'
    simp only [evalTagList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Spin1Tag.adj_e0, Spin1Tag.adj_em1, U1Couplings.coeff_e0, U1Couplings.coeff_ep1,
      Int.cast_one, Int.cast_ofNat] at hc'
    have hf : J.ep1 * (qCoeffAt Q i .e0 .f0 - qCoeffAt Q (i + 1) .f0 .e0) = 0 := by
      linear_combination (hc' / 36 - (J.e0 : ℂ) * hp1) / 3
    exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hep1)
  exact ⟨hp1, hp2, hp3⟩

private lemma qCoeffAt_shift_eq {N : ℕ} [NeZero N]
    {Q' : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hQ'_trans : ∀ r : ZMod N, translateOp r Q' = Q') (j : ZMod N) (a b : Spin1Tag) :
    qCoeffAt Q' j a b = qCoeff Q' a b := by
  rw [qCoeff_def, qCoeffAt_def, qCoeffAt_def]
  conv_lhs => rw [← hQ'_trans j, repr_spin1Basis_translateOp]
  have e0 : ∀ k : ZMod N, k + j = j ↔ k = 0 :=
    fun k ↦ ⟨fun h ↦ by linear_combination h, fun h ↦ by simp [h]⟩
  have e1 : ∀ k : ZMod N, k + j = j + 1 ↔ k = 1 :=
    fun k ↦ ⟨fun h ↦ by linear_combination h, fun h ↦ by simp [h, add_comm]⟩
  congr 1; funext k; simp only [twoSiteKey_apply, e0, e1, zero_add]

/-- Weight-`0` non-doubling pairings and anti-Hermiticity constraints for any canonical
$3$-local witness `Q'` when `6 ≤ N` and `J.ep1 ≠ 0`. -/
theorem qPairings_of_witness {N : ℕ} [NeZero N] (hN : 6 ≤ N) (J : U1Couplings) (hep1 : J.ep1 ≠ 0)
    {Q' : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ} (hQ'_herm : Q'ᴴ = -Q')
    (hQ'_trans : ∀ r : ZMod N, translateOp r Q' = Q') (hQ'_len : opLen spin1Basis Q' ≤ 3)
    (hQ'_proj : strictlyLocalProj spin1Basis 3 Q' = iteratedDoublingSum (u1H2 N J) 3)
    (hQ'_comm : spin1Len N ⁅Q', u1Hamiltonian N J⁆ ≤ 2) :
    qCoeff Q' .ep1 .fm1 = qCoeff Q' .fp1 .em1 ∧ qCoeff Q' .e0 .f0 = qCoeff Q' .f0 .e0 ∧
      qCoeff Q' .em1 .fp1 = qCoeff Q' .fm1 .ep1 ∧
      qCoeff Q' .em1 .fp1 = -star (qCoeff Q' .ep1 .fm1) ∧
      star (qCoeff Q' .e0 .f0) = -qCoeff Q' .e0 .f0 := by
  obtain ⟨hp1, hp2, hp3⟩ := fourString_pairing_at hN J hep1 hQ'_len hQ'_proj hQ'_comm 0
  simp only [qCoeffAt_shift_eq hQ'_trans] at hp1 hp2 hp3
  have hherm1 : qCoeff Q' .em1 .fp1 = -star (qCoeff Q' .ep1 .fm1) := by
    have h0 := congrArg
      (fun M ↦ (piKroneckerBasis spin1Basis).repr M (twoSiteKey (0 : ZMod N) .em1 .fp1)) hQ'_herm
    rw [repr_spin1Basis_conjTranspose, map_neg, Finsupp.neg_apply] at h0
    have hadj : Option.map Spin1Tag.adj ∘ twoSiteKey (0 : ZMod N) .em1 .fp1 =
        twoSiteKey 0 .ep1 .fm1 := by
      funext k; simp only [Function.comp_apply, twoSiteKey_apply]; split_ifs <;> rfl
    rw [hadj] at h0
    simp only [← qCoeffAt_def, ← qCoeff_def] at h0
    linear_combination h0
  have hherm2 : star (qCoeff Q' .e0 .f0) = -qCoeff Q' .e0 .f0 := by
    have h0 := congrArg
      (fun M ↦ (piKroneckerBasis spin1Basis).repr M (twoSiteKey (0 : ZMod N) .e0 .f0)) hQ'_herm
    rw [repr_spin1Basis_conjTranspose, map_neg, Finsupp.neg_apply] at h0
    have hadj : Option.map Spin1Tag.adj ∘ twoSiteKey (0 : ZMod N) .e0 .f0 =
        twoSiteKey 0 .e0 .f0 := by
      funext k; simp only [Function.comp_apply, twoSiteKey_apply]; split_ifs <;> rfl
    rw [hadj] at h0
    simp only [← qCoeffAt_def, ← qCoeff_def] at h0
    exact h0
  exact ⟨hp1, hp2, hp3, hherm1, hherm2⟩

/-- Coefficient $c_{i1}(H)$ multiplying $q_1$ in $E_i$ (`lines 1110-1124`). -/
def coeffC1 (i : Fin 11) (J : U1Couplings) : ℂ := match i with
  | 0 => J.fp2 | 1 => J.ep1 - J.fp1 | 2 => 3 * (J.f0 : ℂ) | 3 => (J.e0 : ℂ)
  | 4 => -2 * J.em1 | 5 => -(J.e0 : ℂ) | 6 => 0 | 7 => J.fp2 | 8 => 0
  | 9 => 3 * (J.f0 : ℂ) | 10 => 2 * J.fm1

/-- Coefficient $c_{i2}(H)$ multiplying $q_2$ in $E_i$ (`lines 1110-1124`). -/
def coeffC2 (i : Fin 11) (J : U1Couplings) : ℂ := match i with
  | 2 => -J.ep1 | 3 => -3 * J.ep1 | 5 => 3 * J.fp1 | 8 => -2 * J.fp2 | 9 => -J.fp1 | _ => 0

/-- Coefficient $c_{i3}(H)$ multiplying $q_3$ in $E_i$ (`lines 1110-1124`). -/
def coeffC3 (i : Fin 11) (J : U1Couplings) : ℂ := match i with
  | 4 => -2 * J.ep1 | 10 => 2 * J.fp1 | _ => 0

theorem coeffC1_def (i : Fin 11) (J : U1Couplings) : coeffC1 i J = match i with
    | 0 => J.fp2 | 1 => J.ep1 - J.fp1 | 2 => 3 * (J.f0 : ℂ) | 3 => (J.e0 : ℂ)
    | 4 => -2 * J.em1 | 5 => -(J.e0 : ℂ) | 6 => 0 | 7 => J.fp2 | 8 => 0
    | 9 => 3 * (J.f0 : ℂ) | 10 => 2 * J.fm1 := by rfl

theorem coeffC2_def (i : Fin 11) (J : U1Couplings) : coeffC2 i J = match i with
    | 2 => -J.ep1 | 3 => -3 * J.ep1 | 5 => 3 * J.fp1 | 8 => -2 * J.fp2 | 9 => -J.fp1
    | _ => 0 := by rfl

theorem coeffC3_def (i : Fin 11) (J : U1Couplings) :
    coeffC3 i J = match i with | 4 => -2 * J.ep1 | 10 => 2 * J.fp1 | _ => 0 := by rfl

/-- Cubic right-hand side polynomials $R_1, \dots, R_{11}$ (`lines 1128-1150`). -/
noncomputable def polyR (i : Fin 11) (J : U1Couplings) : ℂ := match i with
  | 0 => J.ep1 ^ 3 + 2 * J.ep1 ^ 2 * J.fp1 + J.ep1 * J.e0 * J.fp2 / 2 - 3 * J.ep1 * J.fp1 ^ 2 -
      9 * J.ep1 * J.fp2 * J.f0 / 2 - 3 * J.ep1 * J.fp2 * J.h + J.em1 * J.fp2 ^ 2 / 2 +
      3 * J.e0 * J.fp1 * J.fp2 / 2 - 3 * J.fp1 * J.fp2 * J.f0 / 2 + 3 * J.fp1 * J.fp2 * J.h -
      J.fp2 ^ 2 * J.fm1 / 2
  | 1 => J.ep1 ^ 2 * J.e0 / 2 + 15 * J.ep1 ^ 2 * J.f0 / 2 + 3 * J.ep1 ^ 2 * J.h -
      J.ep1 * J.em1 * J.fp2 / 2 - 3 * J.ep1 * J.fp2 * J.fm1 / 2 + 3 * J.em1 * J.fp1 * J.fp2 / 2 -
      J.e0 * J.fp1 ^ 2 / 2 - 15 * J.fp1 ^ 2 * J.f0 / 2 - 3 * J.fp1 ^ 2 * J.h +
      J.fp1 * J.fp2 * J.fm1 / 2
  | 2 => J.ep1 ^ 2 * J.em1 / 6 - 3 * J.ep1 ^ 2 * J.fm1 / 2 + J.ep1 * J.em1 * J.fp1 / 2 -
      J.ep1 * J.e0 ^ 2 / 3 + 3 * J.ep1 * J.e0 * J.f0 / 2 + 5 * J.ep1 * J.fp1 * J.fm1 / 6 -
      J.ep1 * J.fp2 * J.fm2 / 6 + 27 * J.ep1 * J.f0 ^ 2 / 2 - 9 * J.ep1 * J.f0 * J.h -
      3 * J.em1 * J.fp2 * J.f0 / 2 - 3 * J.e0 * J.fp1 * J.f0 / 2 - 9 * J.fp1 * J.f0 ^ 2 / 2 +
      9 * J.fp1 * J.f0 * J.h + 3 * J.fp2 * J.fm1 * J.f0 / 2
  | 3 => -J.ep1 ^ 2 * J.em1 / 2 + J.ep1 ^ 2 * J.fm1 / 2 - 3 * J.ep1 * J.em1 * J.fp1 / 2 +
      J.ep1 * J.e0 ^ 2 / 2 - 9 * J.ep1 * J.e0 * J.f0 / 2 - 3 * J.ep1 * J.e0 * J.h +
      3 * J.ep1 * J.fp1 * J.fm1 / 2 + J.ep1 * J.fp2 * J.fm2 / 2 + 3 * J.em1 * J.e0 * J.fp2 / 2 -
      J.e0 ^ 2 * J.fp1 / 2 - 3 * J.e0 * J.fp1 * J.f0 / 2 + 3 * J.e0 * J.fp1 * J.h -
      3 * J.e0 * J.fp2 * J.fm1 / 2
  | 4 => -J.ep1 ^ 2 * J.fm2 - 3 * J.ep1 * J.e0 * J.fm1 + J.ep1 * J.fp1 * J.fm2 +
      15 * J.ep1 * J.fm1 * J.f0 + 6 * J.ep1 * J.fm1 * J.h + J.em1 ^ 2 * J.fp2 +
      3 * J.em1 * J.e0 * J.fp1 - 15 * J.em1 * J.fp1 * J.f0 - 6 * J.em1 * J.fp1 * J.h -
      J.em1 * J.fp2 * J.fm1
  | 5 => -3 * J.ep1 * J.em1 * J.fp1 / 2 + J.ep1 * J.e0 ^ 2 / 2 + 3 * J.ep1 * J.e0 * J.f0 / 2 -
      3 * J.ep1 * J.e0 * J.h + 3 * J.ep1 * J.fp1 * J.fm1 / 2 + 3 * J.em1 * J.e0 * J.fp2 / 2 -
      J.em1 * J.fp1 ^ 2 / 2 - J.e0 ^ 2 * J.fp1 / 2 + 9 * J.e0 * J.fp1 * J.f0 / 2 +
      3 * J.e0 * J.fp1 * J.h - 3 * J.e0 * J.fp2 * J.fm1 / 2 + J.fp1 ^ 2 * J.fm1 / 2 -
      J.fp1 * J.fp2 * J.fm2 / 2
  | 6 => J.ep1 * J.em1 * J.e0 / 3 - 3 * J.ep1 * J.em1 * J.f0 + J.ep1 * J.e0 * J.fm1 +
      3 * J.ep1 * J.fm1 * J.f0 + J.em1 * J.e0 * J.fp1 + 3 * J.em1 * J.fp1 * J.f0 +
      J.e0 * J.fp1 * J.fm1 / 3 - 2 * J.e0 * J.fp2 * J.fm2 / 3 - 3 * J.fp1 * J.fm1 * J.f0
  | 7 => -3 * J.ep1 ^ 2 * J.fp1 + 3 * J.ep1 * J.e0 * J.fp2 / 2 + 2 * J.ep1 * J.fp1 ^ 2 -
      3 * J.ep1 * J.fp2 * J.f0 / 2 + 3 * J.ep1 * J.fp2 * J.h - J.em1 * J.fp2 ^ 2 / 2 +
      J.e0 * J.fp1 * J.fp2 / 2 + J.fp1 ^ 3 - 9 * J.fp1 * J.fp2 * J.f0 / 2 -
      3 * J.fp1 * J.fp2 * J.h + J.fp2 ^ 2 * J.fm1 / 2
  | 8 => 6 * J.ep1 ^ 2 * J.f0 + J.ep1 * J.em1 * J.fp2 / 3 - 12 * J.ep1 * J.fp1 * J.f0 +
      J.ep1 * J.fp2 * J.fm1 + J.em1 * J.fp1 * J.fp2 - 4 * J.e0 ^ 2 * J.fp2 / 3 +
      6 * J.fp1 ^ 2 * J.f0 + J.fp1 * J.fp2 * J.fm1 / 3 - J.fp2 ^ 2 * J.fm2 / 3
  | 9 => 5 * J.ep1 * J.em1 * J.fp1 / 6 - 3 * J.ep1 * J.e0 * J.f0 / 2 + J.ep1 * J.fp1 * J.fm1 / 2 -
      9 * J.ep1 * J.f0 ^ 2 / 2 + 9 * J.ep1 * J.f0 * J.h - 3 * J.em1 * J.fp1 ^ 2 / 2 +
      3 * J.em1 * J.fp2 * J.f0 / 2 - J.e0 ^ 2 * J.fp1 / 3 + 3 * J.e0 * J.fp1 * J.f0 / 2 +
      J.fp1 ^ 2 * J.fm1 / 6 - J.fp1 * J.fp2 * J.fm2 / 6 + 27 * J.fp1 * J.f0 ^ 2 / 2 -
      9 * J.fp1 * J.f0 * J.h - 3 * J.fp2 * J.fm1 * J.f0 / 2
  | 10 => -3 * J.ep1 * J.e0 * J.fm1 - J.ep1 * J.fp1 * J.fm2 + 15 * J.ep1 * J.fm1 * J.f0 +
      6 * J.ep1 * J.fm1 * J.h + 3 * J.em1 * J.e0 * J.fp1 - 15 * J.em1 * J.fp1 * J.f0 -
      6 * J.em1 * J.fp1 * J.h + J.em1 * J.fp2 * J.fm1 + J.fp1 ^ 2 * J.fm2 - J.fp2 * J.fm1 ^ 2

theorem polyR_def (i : Fin 11) (J : U1Couplings) : polyR i J = match i with
  | 0 => J.ep1 ^ 3 + 2 * J.ep1 ^ 2 * J.fp1 + J.ep1 * J.e0 * J.fp2 / 2 - 3 * J.ep1 * J.fp1 ^ 2 -
      9 * J.ep1 * J.fp2 * J.f0 / 2 - 3 * J.ep1 * J.fp2 * J.h + J.em1 * J.fp2 ^ 2 / 2 +
      3 * J.e0 * J.fp1 * J.fp2 / 2 - 3 * J.fp1 * J.fp2 * J.f0 / 2 + 3 * J.fp1 * J.fp2 * J.h -
      J.fp2 ^ 2 * J.fm1 / 2
  | 1 => J.ep1 ^ 2 * J.e0 / 2 + 15 * J.ep1 ^ 2 * J.f0 / 2 + 3 * J.ep1 ^ 2 * J.h -
      J.ep1 * J.em1 * J.fp2 / 2 - 3 * J.ep1 * J.fp2 * J.fm1 / 2 + 3 * J.em1 * J.fp1 * J.fp2 / 2 -
      J.e0 * J.fp1 ^ 2 / 2 - 15 * J.fp1 ^ 2 * J.f0 / 2 - 3 * J.fp1 ^ 2 * J.h +
      J.fp1 * J.fp2 * J.fm1 / 2
  | 2 => J.ep1 ^ 2 * J.em1 / 6 - 3 * J.ep1 ^ 2 * J.fm1 / 2 + J.ep1 * J.em1 * J.fp1 / 2 -
      J.ep1 * J.e0 ^ 2 / 3 + 3 * J.ep1 * J.e0 * J.f0 / 2 + 5 * J.ep1 * J.fp1 * J.fm1 / 6 -
      J.ep1 * J.fp2 * J.fm2 / 6 + 27 * J.ep1 * J.f0 ^ 2 / 2 - 9 * J.ep1 * J.f0 * J.h -
      3 * J.em1 * J.fp2 * J.f0 / 2 - 3 * J.e0 * J.fp1 * J.f0 / 2 - 9 * J.fp1 * J.f0 ^ 2 / 2 +
      9 * J.fp1 * J.f0 * J.h + 3 * J.fp2 * J.fm1 * J.f0 / 2
  | 3 => -J.ep1 ^ 2 * J.em1 / 2 + J.ep1 ^ 2 * J.fm1 / 2 - 3 * J.ep1 * J.em1 * J.fp1 / 2 +
      J.ep1 * J.e0 ^ 2 / 2 - 9 * J.ep1 * J.e0 * J.f0 / 2 - 3 * J.ep1 * J.e0 * J.h +
      3 * J.ep1 * J.fp1 * J.fm1 / 2 + J.ep1 * J.fp2 * J.fm2 / 2 + 3 * J.em1 * J.e0 * J.fp2 / 2 -
      J.e0 ^ 2 * J.fp1 / 2 - 3 * J.e0 * J.fp1 * J.f0 / 2 + 3 * J.e0 * J.fp1 * J.h -
      3 * J.e0 * J.fp2 * J.fm1 / 2
  | 4 => -J.ep1 ^ 2 * J.fm2 - 3 * J.ep1 * J.e0 * J.fm1 + J.ep1 * J.fp1 * J.fm2 +
      15 * J.ep1 * J.fm1 * J.f0 + 6 * J.ep1 * J.fm1 * J.h + J.em1 ^ 2 * J.fp2 +
      3 * J.em1 * J.e0 * J.fp1 - 15 * J.em1 * J.fp1 * J.f0 - 6 * J.em1 * J.fp1 * J.h -
      J.em1 * J.fp2 * J.fm1
  | 5 => -3 * J.ep1 * J.em1 * J.fp1 / 2 + J.ep1 * J.e0 ^ 2 / 2 + 3 * J.ep1 * J.e0 * J.f0 / 2 -
      3 * J.ep1 * J.e0 * J.h + 3 * J.ep1 * J.fp1 * J.fm1 / 2 + 3 * J.em1 * J.e0 * J.fp2 / 2 -
      J.em1 * J.fp1 ^ 2 / 2 - J.e0 ^ 2 * J.fp1 / 2 + 9 * J.e0 * J.fp1 * J.f0 / 2 +
      3 * J.e0 * J.fp1 * J.h - 3 * J.e0 * J.fp2 * J.fm1 / 2 + J.fp1 ^ 2 * J.fm1 / 2 -
      J.fp1 * J.fp2 * J.fm2 / 2
  | 6 => J.ep1 * J.em1 * J.e0 / 3 - 3 * J.ep1 * J.em1 * J.f0 + J.ep1 * J.e0 * J.fm1 +
      3 * J.ep1 * J.fm1 * J.f0 + J.em1 * J.e0 * J.fp1 + 3 * J.em1 * J.fp1 * J.f0 +
      J.e0 * J.fp1 * J.fm1 / 3 - 2 * J.e0 * J.fp2 * J.fm2 / 3 - 3 * J.fp1 * J.fm1 * J.f0
  | 7 => -3 * J.ep1 ^ 2 * J.fp1 + 3 * J.ep1 * J.e0 * J.fp2 / 2 + 2 * J.ep1 * J.fp1 ^ 2 -
      3 * J.ep1 * J.fp2 * J.f0 / 2 + 3 * J.ep1 * J.fp2 * J.h - J.em1 * J.fp2 ^ 2 / 2 +
      J.e0 * J.fp1 * J.fp2 / 2 + J.fp1 ^ 3 - 9 * J.fp1 * J.fp2 * J.f0 / 2 -
      3 * J.fp1 * J.fp2 * J.h + J.fp2 ^ 2 * J.fm1 / 2
  | 8 => 6 * J.ep1 ^ 2 * J.f0 + J.ep1 * J.em1 * J.fp2 / 3 - 12 * J.ep1 * J.fp1 * J.f0 +
      J.ep1 * J.fp2 * J.fm1 + J.em1 * J.fp1 * J.fp2 - 4 * J.e0 ^ 2 * J.fp2 / 3 +
      6 * J.fp1 ^ 2 * J.f0 + J.fp1 * J.fp2 * J.fm1 / 3 - J.fp2 ^ 2 * J.fm2 / 3
  | 9 => 5 * J.ep1 * J.em1 * J.fp1 / 6 - 3 * J.ep1 * J.e0 * J.f0 / 2 + J.ep1 * J.fp1 * J.fm1 / 2 -
      9 * J.ep1 * J.f0 ^ 2 / 2 + 9 * J.ep1 * J.f0 * J.h - 3 * J.em1 * J.fp1 ^ 2 / 2 +
      3 * J.em1 * J.fp2 * J.f0 / 2 - J.e0 ^ 2 * J.fp1 / 3 + 3 * J.e0 * J.fp1 * J.f0 / 2 +
      J.fp1 ^ 2 * J.fm1 / 6 - J.fp1 * J.fp2 * J.fm2 / 6 + 27 * J.fp1 * J.f0 ^ 2 / 2 -
      9 * J.fp1 * J.f0 * J.h - 3 * J.fp2 * J.fm1 * J.f0 / 2
  | 10 => -3 * J.ep1 * J.e0 * J.fm1 - J.ep1 * J.fp1 * J.fm2 + 15 * J.ep1 * J.fm1 * J.f0 +
      6 * J.ep1 * J.fm1 * J.h + 3 * J.em1 * J.e0 * J.fp1 - 15 * J.em1 * J.fp1 * J.f0 -
      6 * J.em1 * J.fp1 * J.h + J.em1 * J.fp2 * J.fm1 + J.fp1 ^ 2 * J.fm2 - J.fp2 * J.fm1 ^ 2 :=
  by rfl

/-- Equation $E_i$: $c_{i1} q_1 + c_{i2} q_2 + c_{i3} q_3 - R_i$. -/
noncomputable def eqE (i : Fin 11) (J : U1Couplings) (q₁ q₂ q₃ : ℂ) : ℂ :=
  coeffC1 i J * q₁ + coeffC2 i J * q₂ + coeffC3 i J * q₃ - polyR i J

theorem eqE_def (i : Fin 11) (J : U1Couplings) (q₁ q₂ q₃ : ℂ) :
    eqE i J q₁ q₂ q₃ = coeffC1 i J * q₁ + coeffC2 i J * q₂ + coeffC3 i J * q₃ - polyR i J := by rfl

/-- Conjugate equation $E_i^\dagger$:
$-c_{i3}^\dagger q_1 - c_{i2}^\dagger q_2 - c_{i1}^\dagger q_3 - R_i^\dagger$. -/
noncomputable def eqEdag (i : Fin 11) (J : U1Couplings) (q₁ q₂ q₃ : ℂ) : ℂ :=
  -coeffC3 i (conjCouplings J) * q₁ - coeffC2 i (conjCouplings J) * q₂ -
    coeffC1 i (conjCouplings J) * q₃ - polyR i (conjCouplings J)

theorem eqEdag_def (i : Fin 11) (J : U1Couplings) (q₁ q₂ q₃ : ℂ) :
    eqEdag i J q₁ q₂ q₃ = -coeffC3 i (conjCouplings J) * q₁ -
      coeffC2 i (conjCouplings J) * q₂ - coeffC1 i (conjCouplings J) * q₃ -
      polyR i (conjCouplings J) := by rfl

private def eTriple : Fin 11 → Spin1Tag × Spin1Tag × Spin1Tag
  | 0 => (.ep1, .ep1, .fm2) | 1 => (.ep1, .e0, .fm1) | 2 => (.ep1, .em1, .f0)
  | 3 => (.ep1, .fm1, .e0) | 4 => (.ep1, .fm2, .ep1) | 5 => (.e0, .ep1, .fm1)
  | 6 => (.e0, .e0, .f0) | 7 => (.fp1, .fp1, .fm2) | 8 => (.fp2, .fm2, .f0)
  | 9 => (.fp1, .fm1, .f0) | 10 => (.fp1, .fm2, .fp1)

private def expectedRTerms : Fin 11 → List (ℤ × Fin 9 × Fin 9 × Fin 9)
  | 0 => [(36,0,0,0),(72,0,0,4),(18,0,1,3),(-162,0,3,5),(-108,0,3,8),(-108,0,4,4),(54,1,3,4),
      (18,2,3,3),(-18,3,3,6),(-54,3,4,5),(108,3,4,8)]
  | 1 => [(18,0,0,1),(270,0,0,5),(108,0,0,8),(-18,0,2,3),(-54,0,3,6),(-18,1,4,4),(54,2,3,4),
      (18,3,4,6),(-270,4,4,5),(-108,4,4,8)]
  | 2 => [(6,0,0,2),(-54,0,0,6),(-12,0,1,1),(54,0,1,5),(18,0,2,4),(-6,0,3,7),(30,0,4,6),
      (486,0,5,5),(-324,0,5,8),(-54,1,4,5),(-54,2,3,5),(54,3,5,6),(-162,4,5,5),(324,4,5,8)]
  | 3 => [(-18,0,0,2),(18,0,0,6),(18,0,1,1),(-162,0,1,5),(-108,0,1,8),(-54,0,2,4),(18,0,3,7),
      (54,0,4,6),(-18,1,1,4),(54,1,2,3),(-54,1,3,6),(-54,1,4,5),(108,1,4,8)]
  | 4 => [(-36,0,0,7),(-108,0,1,6),(36,0,4,7),(540,0,5,6),(216,0,6,8),(108,1,2,4),(36,2,2,3),
      (-36,2,3,6),(-540,2,4,5),(-216,2,4,8)]
  | 5 => [(18,0,1,1),(54,0,1,5),(-108,0,1,8),(-54,0,2,4),(54,0,4,6),(-18,1,1,4),(54,1,2,3),
      (-54,1,3,6),(162,1,4,5),(108,1,4,8),(-18,2,4,4),(-18,3,4,7),(18,4,4,6)]
  | 6 => [(12,0,1,2),(36,0,1,6),(-108,0,2,5),(108,0,5,6),(36,1,2,4),(-24,1,3,7),(12,1,4,6),
      (108,2,4,5),(-108,4,5,6)]
  | 7 => [(-108,0,0,4),(54,0,1,3),(-54,0,3,5),(108,0,3,8),(72,0,4,4),(18,1,3,4),(-18,2,3,3),
      (18,3,3,6),(-162,3,4,5),(-108,3,4,8),(36,4,4,4)]
  | 8 => [(216,0,0,5),(12,0,2,3),(36,0,3,6),(-432,0,4,5),(-48,1,1,3),(36,2,3,4),(-12,3,3,7),
      (12,3,4,6),(216,4,4,5)]
  | 9 => [(-54,0,1,5),(30,0,2,4),(18,0,4,6),(-162,0,5,5),(324,0,5,8),(-12,1,1,4),(54,1,4,5),
      (54,2,3,5),(-54,2,4,4),(-6,3,4,7),(-54,3,5,6),(6,4,4,6),(486,4,5,5),(-324,4,5,8)]
  | 10 => [(-108,0,1,6),(-36,0,4,7),(540,0,5,6),(216,0,6,8),(108,1,2,4),(36,2,3,6),(-540,2,4,5),
      (-216,2,4,8),(-36,3,6,6),(36,4,4,7)]

private lemma commX3_eq_expectedRTerms (i : Fin 11) (J : U1Couplings) :
    evalCubicList (foldTerms (commX3List (eTriple i).1 (eTriple i).2.1 (eTriple i).2.2))
      (couplingVar J) = (if i = 7 then (36 : ℂ) else -36) * polyR i J := by
  have hdec : ∀ k : Fin 11,
      foldTerms (if k = 7 then commX3List (eTriple k).1 (eTriple k).2.1 (eTriple k).2.2
        else (commX3List (eTriple k).1 (eTriple k).2.1 (eTriple k).2.2).map fun t ↦ (-t.1, t.2)) =
      expectedRTerms k := by decide
  have hpoly : evalCubicList (expectedRTerms i) (couplingVar J) = (36 : ℂ) * polyR i J := by
    fin_cases i <;> simp only [expectedRTerms, evalCubicList, couplingVar, polyR] <;> ring
  have hhi := congrArg (fun L ↦ evalCubicList L (couplingVar J)) (hdec i)
  by_cases hi7 : i = 7
  · subst hi7; simpa [hpoly] using hhi
  · simp only [hi7, ↓reduceIte] at hhi ⊢
    rw [evalCubicList_foldTerms, evalCubicList_map] at hhi
    have hneg : ∀ L : List (ℤ × Fin 9 × Fin 9 × Fin 9),
        (L.map fun b ↦ (((-b.1 : ℤ) : ℂ) * (couplingVar J b.2.1 * couplingVar J b.2.2.1 *
          couplingVar J b.2.2.2))).sum = -evalCubicList L (couplingVar J) := fun L ↦ by
      induction L with
      | nil => simp [evalCubicList]
      | cons _ _ ih => rw [List.map_cons, List.sum_cons, evalCubicList, ih]; push_cast; ring
    rw [hneg, ← evalCubicList_foldTerms] at hhi; linear_combination -hhi - hpoly

private def expectedX2Terms : Fin 11 → List (ℤ × Spin1Tag) × List (ℤ × Spin1Tag)
  | 0 => ([(1, .fm1)], []) | 1 => ([(-1, .fm1)], [(-1, .ep1)])
  | 2 => ([(3, .fm1)], [(1, .e0)]) | 3 => ([(1, .fm1)], [(3, .f0)])
  | 4 => ([(-2, .fm1)], [(2, .fm1)]) | 5 => ([(3, .f0)], [(1, .ep1)]) | 6 => ([], [])
  | 7 => ([(-1, .em1)], []) | 8 => ([], [(2, .e0)])
  | 9 => ([(3, .em1)], [(1, .e0)]) | 10 => ([(2, .em1)], [(-2, .em1)])

private def signE (i : Fin 11) : ℂ := match i with | 7 => -1 | _ => 1

/-- Vanishing of the eleven equations `E_1 .. E_{11}` for any canonical
$3$-local witness `Q'` when `6 ≤ N` and `J.ep1 ≠ 0`. -/
theorem eqE_eq_zero_of_witness {N : ℕ} [NeZero N] (hN : 6 ≤ N) (J : U1Couplings) (hep1 : J.ep1 ≠ 0)
    {Q' : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ} (hQ'_herm : Q'ᴴ = -Q')
    (hQ'_trans : ∀ r : ZMod N, translateOp r Q' = Q') (hQ'_len : opLen spin1Basis Q' ≤ 3)
    (hQ'_proj : strictlyLocalProj spin1Basis 3 Q' = iteratedDoublingSum (u1H2 N J) 3)
    (hQ'_comm : spin1Len N ⁅Q', u1Hamiltonian N J⁆ ≤ 2) (i : Fin 11) :
    eqE i J (qCoeff Q' .ep1 .fm1) (qCoeff Q' .e0 .f0) (qCoeff Q' .em1 .fp1) = 0 := by
  obtain ⟨hp1, hp2, hp3, _, _⟩ :=
    qPairings_of_witness hN J hep1 hQ'_herm hQ'_trans hQ'_len hQ'_proj hQ'_comm
  have hshift1 : ∀ j a, qCoeffAt Q' j a = qCoeff Q' a :=
    fun j a ↦ funext fun b ↦ qCoeffAt_shift_eq hQ'_trans j a b
  have h0 := commX2_vanish_step hN J hQ'_len hQ'_proj hQ'_comm 0
    (eTriple i).1 (eTriple i).2.1 (eTriple i).2.2
  rw [commX3_eq_expectedRTerms] at h0
  have hrl : ∀ k : Fin 11, (rightSumTerms (eTriple k).2.1 (eTriple k).2.2,
      leftSumTerms (eTriple k).1 (eTriple k).2.1) = expectedX2Terms k := by decide
  have hrt : rightSumTerms (eTriple i).2.1 (eTriple i).2.2 = (expectedX2Terms i).1 :=
    congrArg Prod.fst (hrl i)
  have hlt : leftSumTerms (eTriple i).1 (eTriple i).2.1 = (expectedX2Terms i).2 :=
    congrArg Prod.snd (hrl i)
  rw [hrt, hlt] at h0
  simp_rw [hshift1] at h0
  have hC2 : ∀ k : Fin 11, coeffC2 k J = match k with
      | 0 => 0 | 1 => 0 | 2 => -J.ep1 | 3 => -3 * J.ep1 | 4 => 0 | 5 => 3 * J.fp1
      | 6 => 0 | 7 => 0 | 8 => -2 * J.fp2 | 9 => -J.fp1 | 10 => 0 := fun k ↦ by
    fin_cases k <;> rfl
  have hC3 : ∀ k : Fin 11, coeffC3 k J = match k with
      | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => -2 * J.ep1 | 5 => 0 | 6 => 0 | 7 => 0
      | 8 => 0 | 9 => 0 | 10 => 2 * J.fp1 := fun k ↦ by fin_cases k <;> rfl
  have hsE : ∀ k : Fin 11, signE k = match k with
      | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => -1 | 8 => 1
      | 9 => 1 | 10 => 1 := fun k ↦ by fin_cases k <;> rfl
  have hX2 : J.coeff (eTriple i).2.2.adj *
        evalTagList (expectedX2Terms i).1 (qCoeff Q' (eTriple i).1) -
      J.coeff (eTriple i).1 *
        evalTagList (expectedX2Terms i).2 (fun p ↦ qCoeff Q' p (eTriple i).2.2) =
      signE i * (coeffC1 i J * qCoeff Q' .ep1 .fm1 +
        coeffC2 i J * qCoeff Q' .e0 .f0 + coeffC3 i J * qCoeff Q' .em1 .fp1) := by
    rw [hC2, hC3, hsE]
    fin_cases i <;>
      dsimp only [eTriple, expectedX2Terms, coeffC1] <;>
      simp only [evalTagList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Spin1Tag.adj_ep1, Spin1Tag.adj_e0, Spin1Tag.adj_fp1, Spin1Tag.adj_f0, Spin1Tag.adj_fm1,
        Spin1Tag.adj_fm2, U1Couplings.coeff_ep1, U1Couplings.coeff_e0, U1Couplings.coeff_em1,
        U1Couplings.coeff_fp2, U1Couplings.coeff_fp1, U1Couplings.coeff_f0, U1Couplings.coeff_fm1,
        U1Couplings.em1_def, U1Couplings.fm1_def, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
        hp1, hp2, hp3] <;> ring
  rw [hX2] at h0
  by_cases hi7 : i = 7
  · subst hi7; simp only [↓reduceIte, signE, neg_one_mul, eqE_def] at h0 ⊢
    linear_combination -h0 / 36
  · have hs : signE i = 1 := by fin_cases i <;> first | exact absurd rfl hi7 | rfl
    simp only [hi7, ↓reduceIte, hs, one_mul, eqE_def] at h0 ⊢; linear_combination h0 / 36

/-- Vanishing of the conjugate equations `E_1† .. E_{11}†` for any
canonical $3$-local witness `Q'` when `6 ≤ N` and `J.ep1 ≠ 0`. -/
theorem eqEdag_eq_zero_of_witness {N : ℕ} [NeZero N] (hN : 6 ≤ N) (J : U1Couplings)
    (hep1 : J.ep1 ≠ 0) {Q' : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ} (hQ'_herm : Q'ᴴ = -Q')
    (hQ'_trans : ∀ r : ZMod N, translateOp r Q' = Q') (hQ'_len : opLen spin1Basis Q' ≤ 3)
    (hQ'_proj : strictlyLocalProj spin1Basis 3 Q' = iteratedDoublingSum (u1H2 N J) 3)
    (hQ'_comm : spin1Len N ⁅Q', u1Hamiltonian N J⁆ ≤ 2) (i : Fin 11) :
    eqEdag i J (qCoeff Q' .ep1 .fm1) (qCoeff Q' .e0 .f0) (qCoeff Q' .em1 .fp1) = 0 := by
  obtain ⟨_, _, _, hh1, hh2⟩ :=
    qPairings_of_witness hN J hep1 hQ'_herm hQ'_trans hQ'_len hQ'_proj hQ'_comm
  have hE := congrArg star
    (eqE_eq_zero_of_witness hN J hep1 hQ'_herm hQ'_trans hQ'_len hQ'_proj hQ'_comm i)
  have hC1 : star (coeffC1 i J) = coeffC1 i (conjCouplings J) := by
    fin_cases i <;> simp [coeffC1, Complex.conj_ofReal]
  have hC2 : star (coeffC2 i J) = coeffC2 i (conjCouplings J) := by fin_cases i <;> simp [coeffC2]
  have hC3 : star (coeffC3 i J) = coeffC3 i (conjCouplings J) := by fin_cases i <;> simp [coeffC3]
  have hR : star (polyR i J) = polyR i (conjCouplings J) := by
    fin_cases i <;> simp [polyR, Complex.conj_ofReal]
  have hs1 : star (qCoeff Q' .ep1 .fm1) = -qCoeff Q' .em1 .fp1 := by rw [hh1]; simp
  have hs3 : star (qCoeff Q' .em1 .fp1) = -qCoeff Q' .ep1 .fm1 := by rw [hh1]; simp
  rw [eqE_def, star_sub, star_add, star_add, star_mul, star_mul, star_mul, hC1, hC2, hC3, hR,
    hs1, hh2, hs3, star_zero] at hE
  rw [eqEdag_def]; linear_combination hE

end PairingsAndEquations

end Papers.arxiv_2608_17548

end
