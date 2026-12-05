module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bachner, "Linear sofic
   representations of amenable algebras", arXiv:2602.05039 (v3),
   https://arxiv.org/abs/2602.05039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.MarkedGroup.Orderable
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Papers.arxiv_2602_05039.AbelsGroup

import PaperLib.LinearAlgebra.GeneralLinearGroup.Malcev
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Orderability, Domain Group Algebra, Residual Finiteness, and Mal'cev Rank Bound for `AbelsGroup`

This module formalizes the order-theoretic, algebraic, and representation-theoretic properties of
Abels' group `AbelsGroup p` (`p` prime) needed in Subsection 6.1 of Benjamin Bachner,
*Linear sofic representations of amenable algebras* (`arXiv:2602.05039v3`), under standard Lean
axioms:

1. **Four-tier bi-positive cone (`abelsBiPositiveCone`) and domain property**:
   proves `Group.IsBiOrderable (AbelsGroup p)`, `IsMulTorsionFree (AbelsGroup p)`,
   `UniqueProds (AbelsGroup p)`, and `IsDomain (MonoidAlgebra K (AbelsGroup p))` for any field `K`
   and prime `p`.
2. **Mal'cev residual finiteness (`abelsToGLSubringInvPrime`, `instResiduallyFiniteAbelsGroup`)**:
   embeds `AbelsGroup p` into `GL (Fin 4) ↥(Rat.subringInvPrime p)` and deduces residual
   finiteness via Mal'cev's theorem (`Matrix.GeneralLinearGroup.residuallyFinite_of_fg_subgroup`).
3. **Abels' finite-quotient vanishing theorem (`abelsCenterInvP_finiteQuotient_eq_one`,
   `not_residuallyFinite_quotient_abelsCenterOne`)**:
   every homomorphism from `AbelsGroup p` into a finite group killing `abelsCenterOne p` also
   kills `abelsCenterInvP p`, so the central quotient `AbelsGroup p ⧸ ⟨abelsCenterOne p⟩` is not
   residually finite.
4. **Mal'cev linear-representation rank bound (`ker_abelsCenterOne_le_ker_abelsCenterInvP`,
   `rank_abelsCenterInvP_sub_one_le`, `normRank_abelsCenterInvP_sub_one_le`)**:
   for every field `K`, dimension `m : ℕ`, and `ρ : AbelsGroup p →* GL (Fin m) K`,
   `((ρ (abelsCenterInvP p)).1 - 1).normRank ≤ ((ρ (abelsCenterOne p)).1 - 1).normRank`.

## Main declarations

- `Papers.«arxiv-2602.05039».abelsBiPositiveCone`,
  `Papers.«arxiv-2602.05039».isBiOrderable_abelsGroup`,
  `Papers.«arxiv-2602.05039».instIsMulTorsionFreeAbelsGroup`,
  `Papers.«arxiv-2602.05039».instUniqueProdsAbelsGroup`,
  `Papers.«arxiv-2602.05039».instIsDomainMonoidAlgebraAbelsGroup`
- `Papers.«arxiv-2602.05039».abelsToGLSubringInvPrime`,
  `Papers.«arxiv-2602.05039».instResiduallyFiniteAbelsGroup`,
  `Papers.«arxiv-2602.05039».abelsCenterInvP_finiteQuotient_eq_one`,
  `Papers.«arxiv-2602.05039».not_residuallyFinite_quotient_abelsCenterOne`
- `Papers.«arxiv-2602.05039».ker_abelsCenterOne_le_ker_abelsCenterInvP`,
  `Papers.«arxiv-2602.05039».rank_abelsCenterInvP_sub_one_le`,
  `Papers.«arxiv-2602.05039».normRank_abelsCenterInvP_sub_one_le`

## Source correspondence

Anchored to
`Linear_sofic_representations_of_amenable_algebras_12.tex`
(Subsection 6.1 `\label{subsec:abels}`, lines 882–908).
-/

public section

namespace Papers.arxiv_2602_05039

/-! ### 1. Four-Tier Bi-Positive Cone, Bi-Orderability, Torsion-Freeness, and `IsDomain` -/

section BiOrderableAndDomain

private def leftPositiveConeOfOrderedAdd (A : Type*) [AddCommGroup A] [LinearOrder A]
    [IsOrderedAddMonoid A] : Group.LeftPositiveCone (Multiplicative A) where
  carrier := {x : Multiplicative A | 0 < Multiplicative.toAdd x}
  mul_mem' {a b} ha hb := by
    change 0 < Multiplicative.toAdd a + Multiplicative.toAdd b
    exact add_pos ha hb
  one_notMem' := by change ¬ (0 : A) < 0; exact lt_irrefl 0
  trichotomy' x := by
    rcases lt_trichotomy 0 (Multiplicative.toAdd x) with hpos | h0 | hneg
    · exact Or.inr (Or.inl hpos)
    · exact Or.inl (Multiplicative.toAdd.injective h0.symm)
    · refine Or.inr (Or.inr ?_)
      change 0 < -Multiplicative.toAdd x
      exact neg_pos.mpr hneg

private def leftPositiveConeOfKer {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (PH : Group.LeftPositiveCone H) (PK : Group.LeftPositiveCone φ.ker) :
    Group.LeftPositiveCone G where
  carrier := {g : G | φ g ∈ PH ∨ ∃ hg : g ∈ φ.ker, (⟨g, hg⟩ : φ.ker) ∈ PK}
  mul_mem' {a b} ha hb := by
    rcases ha with haH | ⟨haK, haP⟩ <;> rcases hb with hbH | ⟨hbK, hbP⟩
    · exact Or.inl (map_mul φ a b ▸ PH.mul_mem haH hbH)
    · exact Or.inl (by rw [map_mul, MonoidHom.mem_ker.mp hbK, mul_one]; exact haH)
    · exact Or.inl (by rw [map_mul, MonoidHom.mem_ker.mp haK, one_mul]; exact hbH)
    · exact Or.inr ⟨φ.ker.mul_mem haK hbK, PK.mul_mem haP hbP⟩
  one_notMem' := by
    rintro (h1 | ⟨_, h2⟩)
    · exact PH.one_notMem (map_one φ ▸ h1)
    · exact PK.one_notMem h2
  trichotomy' g := by
    rcases PH.trichotomy (φ g) with h1 | hpos | hneg
    · have hgK : g ∈ φ.ker := MonoidHom.mem_ker.mpr h1
      rcases PK.trichotomy ⟨g, hgK⟩ with hk1 | hkpos | hkneg
      · exact Or.inl (congrArg Subtype.val hk1)
      · exact Or.inr (Or.inl (Or.inr ⟨hgK, hkpos⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨φ.ker.inv_mem hgK, hkneg⟩))
    · exact Or.inr (Or.inl (Or.inl hpos))
    · exact Or.inr (Or.inr (Or.inl (by rw [map_inv]; exact hneg)))

private lemma conj_unitri_sub_one_entry {p : ℕ} [Fact p.Prime] (g : AbelsGroup p)
    {x : AbelsGroup p} (hx : x ∈ (abelsDiagHom p).ker) :
    let d₁ : ℚ := (p : ℚ) ^ abelsExp₁ p g
    let d₂ : ℚ := (p : ℚ) ^ abelsExp₂ p g
    (g * x * g⁻¹).1.1 0 1 = x.1.1 0 1 * d₁⁻¹ ∧
    (g * x * g⁻¹).1.1 1 2 = d₁ * x.1.1 1 2 * d₂⁻¹ ∧
    (g * x * g⁻¹).1.1 2 3 = d₂ * x.1.1 2 3 ∧
    (x.1.1 0 1 = 0 → x.1.1 1 2 = 0 → (g * x * g⁻¹).1.1 0 2 = x.1.1 0 2 * d₂⁻¹) ∧
    (x.1.1 1 2 = 0 → x.1.1 2 3 = 0 → (g * x * g⁻¹).1.1 1 3 = d₁ * x.1.1 1 3) ∧
    (x.1.1 0 1 = 0 → x.1.1 1 2 = 0 → x.1.1 2 3 = 0 → x.1.1 0 2 = 0 → x.1.1 1 3 = 0 →
      (g * x * g⁻¹).1.1 0 3 = x.1.1 0 3) := by
  intro d₁ d₂
  let N : Matrix (Fin 4) (Fin 4) ℚ := x.1.1 - 1
  have hN (r c : Fin 4) : N r c = if r < c then x.1.1 r c else 0 := by
    rcases lt_trichotomy r c with h | rfl | h
    · simp [N, h, Matrix.one_apply_ne h.ne]
    · simp [N, unitri_diag_eq_one hx r]
    · simp [N, not_lt_of_gt h, abelsGroup_entry_eq_zero_of_lt x h, Matrix.one_apply_ne h.ne']
  have hconj_mat : (g * x * g⁻¹).1.1 = 1 + g.1.1 * N * (g⁻¹).1.1 := by
    have hgg : g.1.1 * (g⁻¹).1.1 = 1 := by
      change (g * g⁻¹).1.1 = 1; rw [mul_inv_cancel]; rfl
    change g.1.1 * x.1.1 * (g⁻¹).1.1 = 1 + g.1.1 * (x.1.1 - 1) * (g⁻¹).1.1
    rw [mul_sub, sub_mul, mul_one, hgg, add_sub_cancel]
  have entry (r c : Fin 4) (hrc : r < c) :
      (g * x * g⁻¹).1.1 r c = ∑ a : Fin 4, ∑ b : Fin 4, g.1.1 r a * N a b * (g⁻¹).1.1 b c := by
    rw [hconj_mat, Matrix.add_apply, Matrix.one_apply_ne hrc.ne, zero_add, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hg0 : g.1.1 0 0 = 1 := abelsGroup_entry_zero_zero g
  have hg1 : g.1.1 1 1 = d₁ := abelsGroup_entry_one_one p g
  have hg2 : g.1.1 2 2 = d₂ := abelsGroup_entry_two_two p g
  have hg3 : g.1.1 3 3 = 1 := abelsGroup_entry_three_three g
  have hgi0 : (g⁻¹).1.1 0 0 = 1 := by rw [abelsGroup_inv_diag, hg0, inv_one]
  have hgi1 : (g⁻¹).1.1 1 1 = d₁⁻¹ := by rw [abelsGroup_inv_diag, hg1]
  have hgi2 : (g⁻¹).1.1 2 2 = d₂⁻¹ := by rw [abelsGroup_inv_diag, hg2]
  have hgi3 : (g⁻¹).1.1 3 3 = 1 := by rw [abelsGroup_inv_diag, hg3, inv_one]
  have hg10 := abelsGroup_entry_eq_zero_of_lt g (by decide : (0 : Fin 4) < 1)
  have hg20 := abelsGroup_entry_eq_zero_of_lt g (by decide : (0 : Fin 4) < 2)
  have hg21 := abelsGroup_entry_eq_zero_of_lt g (by decide : (1 : Fin 4) < 2)
  have hgi21 := abelsGroup_entry_eq_zero_of_lt g⁻¹ (by decide : (1 : Fin 4) < 2)
  have hgi31 := abelsGroup_entry_eq_zero_of_lt g⁻¹ (by decide : (1 : Fin 4) < 3)
  have hgi32 := abelsGroup_entry_eq_zero_of_lt g⁻¹ (by decide : (2 : Fin 4) < 3)
  refine ⟨?_, ?_, ?_, fun h01 h12 ↦ ?_, fun h12 h23 ↦ ?_, fun h01 h12 h23 h02 h13 ↦ ?_⟩
  · rw [entry 0 1 (by decide)]
    simp only [Fin.sum_univ_four, hN, hg0, hgi1, hgi21, hgi31]
    simp
  · rw [entry 1 2 (by decide)]
    simp only [Fin.sum_univ_four, hN, hg10, hg1, hgi2, hgi32]
    simp
  · rw [entry 2 3 (by decide)]
    simp only [Fin.sum_univ_four, hN, hg20, hg21, hg2, hgi3]
    simp
  · rw [entry 0 2 (by decide)]
    simp only [Fin.sum_univ_four, hN, h01, h12, hg0, hgi2, hgi32]
    simp
  · rw [entry 1 3 (by decide)]
    simp only [Fin.sum_univ_four, hN, h12, h23, hg10, hg1, hgi3]
    simp
  · rw [entry 0 3 (by decide)]
    simp only [Fin.sum_univ_four, hN, h01, h02, h12, h13, h23, hg0, hgi3]
    simp

/-- Explicit four-tier lexicographic `Group.BiPositiveCone (AbelsGroup p)` ordered first by
diagonal exponents `(m, n) ∈ ℤ × ℤ`, then by the first superdiagonal `(M₀₁, M₁₂, M₂₃)`, then by
the second superdiagonal `(M₀₂, M₁₃)`, and finally by the central corner entry `M₀₃`. -/
noncomputable def abelsBiPositiveCone (p : ℕ) [Fact p.Prime] :
    Group.BiPositiveCone (AbelsGroup p) := by
  let PZ := leftPositiveConeOfOrderedAdd ℤ
  let PQ := leftPositiveConeOfOrderedAdd ℚ
  let splitZ2 : Multiplicative (ℤ × ℤ) →* Multiplicative ℤ × Multiplicative ℤ :=
    { toFun z := (Multiplicative.ofAdd (Multiplicative.toAdd z).1,
        Multiplicative.ofAdd (Multiplicative.toAdd z).2)
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hsplit_inj : Function.Injective splitZ2 := fun a b h ↦
    Multiplicative.toAdd.injective <| Prod.ext
      (congrArg (fun q : Multiplicative ℤ × Multiplicative ℤ ↦ Multiplicative.toAdd q.1) h)
      (congrArg (fun q : Multiplicative ℤ × Multiplicative ℤ ↦ Multiplicative.toAdd q.2) h)
  let PZ2 := (PZ.prodLex PZ).comap splitZ2 hsplit_inj
  let PQ3 := PQ.prodLex (PQ.prodLex PQ)
  let PU2 := PQ3.comap (abelsSecondSuperHom p) (abelsSecondSuperHom_injective p)
  let PU1 := leftPositiveConeOfKer (abelsSuperDiagHom p) PQ3 PU2
  let PG := leftPositiveConeOfKer (abelsDiagHom p) PZ2 PU1
  refine { toLeftPositiveCone := PG, conj_mem' := fun g {x} hx ↦ ?_ }
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hd1_pos : (0 : ℚ) < (p : ℚ) ^ abelsExp₁ p g := zpow_pos hp_pos _
  have hd2_pos : (0 : ℚ) < (p : ℚ) ^ abelsExp₂ p g := zpow_pos hp_pos _
  have hd1i_pos : (0 : ℚ) < ((p : ℚ) ^ abelsExp₁ p g)⁻¹ := inv_pos.mpr hd1_pos
  have hd2i_pos : (0 : ℚ) < ((p : ℚ) ^ abelsExp₂ p g)⁻¹ := inv_pos.mpr hd2_pos
  rcases hx with hdiag | ⟨hxU1, hxPU1⟩
  · refine Or.inl ?_
    have hcomm : abelsDiagHom p (g * x * g⁻¹) = abelsDiagHom p x := by
      rw [map_mul, map_mul, map_inv, mul_comm (abelsDiagHom p g), mul_assoc,
        mul_inv_cancel, mul_one]
    rwa [hcomm]
  · have hgxU1 : g * x * g⁻¹ ∈ (abelsDiagHom p).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hxU1,
        mul_one, mul_inv_cancel]
    refine Or.inr ⟨hgxU1, ?_⟩
    obtain ⟨e01, e12, e23, e02, e13, e03⟩ := conj_unitri_sub_one_entry g hxU1
    rcases hxPU1 with hsup | ⟨hxU2, hxPU2⟩
    · refine Or.inl ?_
      change abelsSuperDiagHom p ⟨g * x * g⁻¹, hgxU1⟩ ∈ PQ3
      change abelsSuperDiagHom p ⟨x, hxU1⟩ ∈ PQ3 at hsup
      simp only [PQ3, Group.LeftPositiveCone.mem_prodLex_iff, PQ, leftPositiveConeOfOrderedAdd,
        abelsSuperDiagHom_apply, ofAdd_eq_one] at hsup ⊢
      rcases hsup with h1 | ⟨h10, h2 | ⟨h20, h3⟩⟩
      · exact Or.inl (by rw [e01]; exact mul_pos h1 hd1i_pos)
      · exact Or.inr ⟨by rw [e01, h10, zero_mul],
          Or.inl (by rw [e12]; exact mul_pos (mul_pos hd1_pos h2) hd2i_pos)⟩
      · exact Or.inr ⟨by rw [e01, h10, zero_mul], Or.inr ⟨by rw [e12, h20, mul_zero, zero_mul],
          by rw [e23]; exact mul_pos hd2_pos h3⟩⟩
    · obtain ⟨h01, h12, h23⟩ := mem_ker_abelsSuperDiagHom_iff.mp hxU2
      have hgxU2 : (⟨g * x * g⁻¹, hgxU1⟩ : (abelsDiagHom p).ker) ∈ (abelsSuperDiagHom p).ker :=
        mem_ker_abelsSuperDiagHom_iff.mpr
          ⟨by rw [e01, h01, zero_mul], by rw [e12, h12, mul_zero, zero_mul],
            by rw [e23, h23, mul_zero]⟩
      refine Or.inr ⟨hgxU2, ?_⟩
      simp only [PU2, Group.LeftPositiveCone.mem_comap_iff, PQ3,
        Group.LeftPositiveCone.mem_prodLex_iff, PQ, leftPositiveConeOfOrderedAdd,
        abelsSecondSuperHom_apply, ofAdd_eq_one] at hxPU2 ⊢
      rcases hxPU2 with h02_pos | ⟨h02_0, h13_pos | ⟨h13_0, h03_pos⟩⟩
      · exact Or.inl (by rw [e02 h01 h12]; exact mul_pos h02_pos hd2i_pos)
      · exact Or.inr ⟨by rw [e02 h01 h12, h02_0, zero_mul],
          Or.inl (by rw [e13 h12 h23]; exact mul_pos hd1_pos h13_pos)⟩
      · exact Or.inr ⟨by rw [e02 h01 h12, h02_0, zero_mul],
          Or.inr ⟨by rw [e13 h12 h23, h13_0, mul_zero],
            by rw [e03 h01 h12 h23 h02_0 h13_0]; exact h03_pos⟩⟩

/-- `AbelsGroup p` is bi-orderable for every prime `p`. -/
theorem isBiOrderable_abelsGroup (p : ℕ) [Fact p.Prime] :
    Group.IsBiOrderable (AbelsGroup p) :=
  Group.isBiOrderable_iff_nonempty_biPositiveCone.mpr ⟨abelsBiPositiveCone p⟩

/-- `AbelsGroup p` is torsion-free for every prime `p`. -/
instance instIsMulTorsionFreeAbelsGroup (p : ℕ) [Fact p.Prime] :
    IsMulTorsionFree (AbelsGroup p) :=
  (isBiOrderable_abelsGroup p).isMulTorsionFree

private lemma uniqueProds_of_biPositiveCone {Γ : Type*} [Group Γ] (B : Group.BiPositiveCone Γ) :
    UniqueProds Γ := by
  let _ : LinearOrder Γ := B.toLeftPositiveCone.toLinearOrder
  have _ : MulLeftMono Γ := B.toLeftPositiveCone.mulLeftMono_toLinearOrder
  have _ : TwoUniqueProds Γ := TwoUniqueProds.of_covariant_right
  exact TwoUniqueProds.toUniqueProds Γ

/-- `AbelsGroup p` has the unique-product property (`UniqueProds`). -/
instance instUniqueProdsAbelsGroup (p : ℕ) [Fact p.Prime] :
    UniqueProds (AbelsGroup p) :=
  uniqueProds_of_biPositiveCone (abelsBiPositiveCone p)

/-- For every field `K` and prime `p`, the group algebra `MonoidAlgebra K (AbelsGroup p)` is an
integral domain (`IsDomain`, i.e., a nontrivial ring with no zero divisors). -/
instance instIsDomainMonoidAlgebraAbelsGroup (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] :
    IsDomain (MonoidAlgebra K (AbelsGroup p)) :=
  inferInstance

end BiOrderableAndDomain

/-! ### 2. Residual Finiteness, Abels' Finite-Quotient Theorem, and Mal'cev Rank Bound -/

section ResidualFinitenessAndMalcev

open scoped Matrix

/-- Canonical injective group homomorphism embedding `AbelsGroup p` into
`GL (Fin 4) ↥(Rat.subringInvPrime p)`. -/
def abelsToGLSubringInvPrime (p : ℕ) [Fact p.Prime] :
    AbelsGroup p →* GL (Fin 4) ↥(Rat.subringInvPrime p) := by
  let toMat (g : AbelsGroup p) : Matrix (Fin 4) (Fin 4) ↥(Rat.subringInvPrime p) :=
    Matrix.of fun i j ↦ ⟨g.1.1 i j, abelsGroup_entry_mem_subringInvPrime g i j⟩
  have hmul (g h : AbelsGroup p) : toMat (g * h) = toMat g * toMat h := by
    ext i j
    change (g.1.1 * h.1.1) i j =
      (Rat.subringInvPrime p).subtype (∑ k : Fin 4, toMat g i k * toMat h k j)
    rw [Matrix.mul_apply, map_sum]; rfl
  have hone : toMat 1 = 1 := by
    ext i j
    change (1 : Matrix (Fin 4) (Fin 4) ℚ) i j =
      ((1 : Matrix (Fin 4) (Fin 4) ↥(Rat.subringInvPrime p)) i j).1
    simp only [Matrix.one_apply]; split_ifs <;> rfl
  exact
    { toFun g := ⟨toMat g, toMat g⁻¹,
        by rw [← hmul, mul_inv_cancel, hone],
        by rw [← hmul, inv_mul_cancel, hone]⟩
      map_one' := Units.ext hone
      map_mul' g h := Units.ext (hmul g h) }

/-- `abelsToGLSubringInvPrime p` is injective. -/
theorem abelsToGLSubringInvPrime_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (abelsToGLSubringInvPrime p) := by
  intro g h hgh
  apply Subtype.ext; apply Units.ext; ext i j
  exact congrArg (fun u : GL (Fin 4) ↥(Rat.subringInvPrime p) ↦ (u.1 i j).1) hgh

/-- **Mal'cev Residual Finiteness of `AbelsGroup p`**: since `AbelsGroup p` is finitely generated
and embeds in `GL (Fin 4) ↥(Rat.subringInvPrime p)` over the integral domain
`Rat.subringInvPrime p`, `AbelsGroup p` is residually finite. -/
instance instResiduallyFiniteAbelsGroup (p : ℕ) [Fact p.Prime] :
    Group.ResiduallyFinite (AbelsGroup p) := by
  have hfg : (abelsToGLSubringInvPrime p).range.FG :=
    (Group.fg_iff_subgroup_fg _).mp
      (Group.fg_of_surjective (abelsToGLSubringInvPrime p).rangeRestrict_surjective)
  have _ : Group.ResiduallyFinite (abelsToGLSubringInvPrime p).range :=
    let _ := hfg
    Matrix.GeneralLinearGroup.residuallyFinite_of_fg_subgroup
      (abelsToGLSubringInvPrime p).range
  refine Group.residuallyFinite_of_forall_exists_finite_monoidHom fun g hg ↦ ?_
  have hrg : (abelsToGLSubringInvPrime p).rangeRestrict g ≠ 1 := fun h1 ↦
    hg (abelsToGLSubringInvPrime_injective p (by simpa using congrArg Subtype.val h1))
  obtain ⟨Q, hGr, hFin, φ, hφ⟩ :=
    Group.residuallyFinite_iff_forall_ne_one.mp inferInstance _ hrg
  exact ⟨Q, hGr, hFin, φ.comp (abelsToGLSubringInvPrime p).rangeRestrict, hφ⟩

/-- **Abels' Finite-Quotient Vanishing Theorem**: for any homomorphism `π : AbelsGroup p →* F` into
a finite group `F`, if `π (abelsCenterOne p) = 1`, then `π (abelsCenterInvP p) = 1`. -/
theorem abelsCenterInvP_finiteQuotient_eq_one {p : ℕ} [Fact p.Prime] {F : Type*} [Group F]
    [Finite F] (π : AbelsGroup p →* F) (hπ : π (abelsCenterOne p) = 1) :
    π (abelsCenterInvP p) = 1 := by
  have hinv_mem : (p : ℚ)⁻¹ ∈ Rat.subringInvPrime p := by
    simpa [Rat.mem_subringInvPrimes, Rat.mem_addSubgroupInvPrimes] using
      Rat.inv_natCast_pow_mem_addSubgroupInvPrime (Fact.out : p.Prime) 1
  let t : F := π (abelsDiag₁ p)⁻¹
  let X : F := π (abelsUnip p 0 1 (by decide) (p : ℚ)⁻¹ hinv_mem)
  let Y : F := π (abelsUnip p 1 3 (by decide) 1 (one_mem _))
  let Z₁ : F := π (abelsCenterInvP p)
  let M : ℕ := orderOf t
  have hM_pos : 1 ≤ M := (isOfFinOrder_of_finite t).orderOf_pos
  have htM : t ^ M = 1 := pow_orderOf_eq_one t
  have hconj := congrArg π (abelsDiag₁_inv_conj_unip01 p M (p : ℚ)⁻¹ hinv_mem)
  simp only [map_mul, map_pow] at hconj
  have ht_inv : π (abelsDiag₁ p) ^ M = (t ^ M)⁻¹ := by rw [← inv_pow]; congr 1; simp [t]
  rw [show π (abelsDiag₁ p)⁻¹ ^ M = t ^ M from rfl, ht_inv, htM, inv_one, one_mul, mul_one]
    at hconj
  have hpM_pos : 1 ≤ p ^ M := Nat.one_le_pow M p (Fact.out : p.Prime).one_lt.le
  have hX_pow : X ^ (p ^ M - 1) = 1 := by
    have hsplit : X ^ (p ^ M) = X ^ (p ^ M - 1) * X := by
      conv_lhs => rw [← Nat.sub_add_cancel hpM_pos, pow_add, pow_one]
    exact mul_right_cancel (by rw [one_mul, ← hsplit, ← hconj])
  have hcomm_XY : X * Y * X⁻¹ = Z₁ * Y := by
    have hc := congrArg π (abelsComm_01_13 p (p : ℚ)⁻¹ hinv_mem)
    simp only [map_mul, map_inv] at hc
    calc X * Y * X⁻¹ = (X * Y * X⁻¹ * Y⁻¹) * Y := by group
      _ = Z₁ * Y := by rw [hc]; dsimp [Z₁]; rw [abelsCenterInvP_def]
  have hXZ₁ : X * Z₁ = Z₁ * X := by
    have hc := congrArg π
      (abelsCenter_comm p (p : ℚ)⁻¹ hinv_mem
        (abelsUnip p 0 1 (by decide) (p : ℚ)⁻¹ hinv_mem))
    simpa [X, Z₁, abelsCenterInvP_def, map_mul] using hc
  have hiter : ∀ k : ℕ, X ^ k * Y * (X ^ k)⁻¹ = Z₁ ^ k * Y := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc X ^ (k + 1) * Y * (X ^ (k + 1))⁻¹
        _ = X * (X ^ k * Y * (X ^ k)⁻¹) * X⁻¹ := by group
        _ = X * (Z₁ ^ k * Y) * X⁻¹ := by rw [ih]
        _ = (X * Z₁ ^ k) * Y * X⁻¹ := by group
        _ = (Z₁ ^ k * X) * Y * X⁻¹ := by rw [Commute.pow_right hXZ₁ k]
        _ = Z₁ ^ k * (X * Y * X⁻¹) := by group
        _ = Z₁ ^ (k + 1) * Y := by rw [hcomm_XY, pow_succ, mul_assoc]
  have hZ₁_pM1 : Z₁ ^ (p ^ M - 1) = 1 := by
    have h := hiter (p ^ M - 1)
    rw [hX_pow, one_mul, inv_one, mul_one] at h
    exact mul_right_cancel (h.symm.trans (one_mul Y).symm)
  have hZ₁_p : Z₁ ^ p = 1 := by
    have hp_pow := congrArg π (abelsCenterInvP_pow_p p)
    rwa [map_pow, hπ] at hp_pow
  have hZ₁_pM : Z₁ ^ (p ^ M) = 1 := by
    have hM_split : p ^ M = p * p ^ (M - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hM_pos, pow_add, pow_one, mul_comm]
    rw [hM_split, pow_mul, hZ₁_p, one_pow]
  calc Z₁ = 1 * Z₁ := (one_mul Z₁).symm
    _ = Z₁ ^ (p ^ M - 1) * Z₁ := by rw [hZ₁_pM1]
    _ = Z₁ ^ (p ^ M) := by rw [← pow_succ, Nat.sub_add_cancel hpM_pos]
    _ = 1 := hZ₁_pM

/-- Abels' quotient `AbelsGroup p ⧸ Subgroup.zpowers (abelsCenterOne p)` is not residually finite.
-/
theorem not_residuallyFinite_quotient_abelsCenterOne (p : ℕ) [Fact p.Prime] :
    ¬ Group.ResiduallyFinite (AbelsGroup p ⧸ Subgroup.zpowers (abelsCenterOne p)) := by
  intro hRF
  let N := Subgroup.zpowers (abelsCenterOne p)
  let q : AbelsGroup p ⧸ N := QuotientGroup.mk (abelsCenterInvP p)
  have hq : q ≠ 1 := fun h1 ↦
    abelsCenterInvP_not_mem_zpowers p ((QuotientGroup.eq_one_iff _).mp h1)
  obtain ⟨F, hGr, hFin, φ, hφ⟩ := Group.residuallyFinite_iff_forall_ne_one.mp hRF q hq
  let _ := hGr; let _ := hFin
  have hπ1 : (φ.comp (QuotientGroup.mk' N)) (abelsCenterOne p) = 1 := by
    change φ (QuotientGroup.mk (abelsCenterOne p)) = 1
    rw [(QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _), map_one]
  exact hφ (abelsCenterInvP_finiteQuotient_eq_one (φ.comp (QuotientGroup.mk' N)) hπ1)

/-- **Mal'cev Linear-Representation Kernel Inclusion**: for every field `K`, dimension `m : ℕ`,
and group homomorphism `ρ : AbelsGroup p →* GL (Fin m) K`, every vector fixed by
`ρ (abelsCenterOne p)` is also fixed by `ρ (abelsCenterInvP p)`. -/
theorem ker_abelsCenterOne_le_ker_abelsCenterInvP {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    {m : ℕ} (ρ : AbelsGroup p →* GL (Fin m) K) :
    LinearMap.ker (((ρ (abelsCenterOne p)).1 - 1).mulVecLin) ≤
      LinearMap.ker (((ρ (abelsCenterInvP p)).1 - 1).mulVecLin) := by
  let z := abelsCenterOne p
  let z₁ := abelsCenterInvP p
  let W : Submodule K (Fin m → K) := LinearMap.ker (((ρ z).1 - 1).mulVecLin)
  have mem_W_iff (v : Fin m → K) : v ∈ W ↔ (ρ z).1 *ᵥ v = v := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      sub_eq_zero]
  have hzg (g : AbelsGroup p) : z * g = g * z := by
    dsimp [z]; rw [abelsCenterOne_def]; exact (abelsCenter_comm p 1 (one_mem _) g).symm
  have hinv (g : AbelsGroup p) {v : Fin m → K} (hv : v ∈ W) : (ρ g).1 *ᵥ v ∈ W := by
    rw [mem_W_iff] at hv ⊢
    calc (ρ z).1 *ᵥ ((ρ g).1 *ᵥ v)
      _ = ((ρ (z * g)).1) *ᵥ v := by rw [map_mul, Units.val_mul, Matrix.mulVec_mulVec]
      _ = ((ρ (g * z)).1) *ᵥ v := by rw [hzg g]
      _ = (ρ g).1 *ᵥ ((ρ z).1 *ᵥ v) := by rw [map_mul, Units.val_mul, Matrix.mulVec_mulVec]
      _ = (ρ g).1 *ᵥ v := by rw [hv]
  let endW (g : AbelsGroup p) : W →ₗ[K] W :=
    { toFun w := ⟨(ρ g).1 *ᵥ w.1, hinv g w.2⟩
      map_add' a b := Subtype.ext (Matrix.mulVec_add (ρ g).1 a.1 b.1)
      map_smul' c a := Subtype.ext (Matrix.mulVec_smul (ρ g).1 c a.1) }
  have hend_one : endW 1 = 1 := LinearMap.ext fun w ↦ Subtype.ext (by simp [endW])
  have hend_mul (g h : AbelsGroup p) : endW (g * h) = endW g * endW h :=
    LinearMap.ext fun w ↦ Subtype.ext <| by
      change (ρ (g * h)).1 *ᵥ w.1 = (ρ g).1 *ᵥ ((ρ h).1 *ᵥ w.1)
      rw [map_mul, Units.val_mul, Matrix.mulVec_mulVec]
  let σ : AbelsGroup p →* LinearMap.GeneralLinearGroup K W :=
    { toFun g := ⟨endW g, endW g⁻¹,
        by rw [← hend_mul, mul_inv_cancel, hend_one],
        by rw [← hend_mul, inv_mul_cancel, hend_one]⟩
      map_one' := Units.ext hend_one
      map_mul' g h := Units.ext (hend_mul g h) }
  have hfg : σ.range.FG :=
    (Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective σ.rangeRestrict_surjective)
  have _ : Group.ResiduallyFinite σ.range :=
    let _ := hfg
    LinearMap.GeneralLinearGroup.residuallyFinite_of_fg_subgroup σ.range
  have hσz : σ.rangeRestrict z = 1 :=
    Subtype.ext <| Units.ext <| LinearMap.ext fun w ↦ Subtype.ext ((mem_W_iff w.1).mp w.2)
  have hσz₁ : σ.rangeRestrict z₁ = 1 := by
    by_contra hne
    obtain ⟨F, hGr, hFin, ψ, hψ⟩ :=
      Group.residuallyFinite_iff_forall_ne_one.mp inferInstance _ hne
    let _ := hGr; let _ := hFin
    exact hψ (abelsCenterInvP_finiteQuotient_eq_one (ψ.comp σ.rangeRestrict)
      (by simp [z, hσz]))
  intro v hv
  have hw : (σ z₁).1 ⟨v, hv⟩ = ⟨v, hv⟩ := by
    have h1 : σ z₁ = 1 := congrArg Subtype.val hσz₁
    rw [h1]; rfl
  have hv₁ : (ρ z₁).1 *ᵥ v = v := congrArg Subtype.val hw
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
    hv₁, sub_self]

/-- **Mal'cev Linear-Representation Rank Inequality**: for every field `K`, dimension `m : ℕ`,
and group homomorphism `ρ : AbelsGroup p →* GL (Fin m) K`,
`((ρ (abelsCenterInvP p)).1 - 1).rank ≤ ((ρ (abelsCenterOne p)).1 - 1).rank`. -/
theorem rank_abelsCenterInvP_sub_one_le {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] {m : ℕ}
    (ρ : AbelsGroup p →* GL (Fin m) K) :
    ((ρ (abelsCenterInvP p)).1 - 1).rank ≤ ((ρ (abelsCenterOne p)).1 - 1).rank := by
  have hker := Submodule.finrank_mono (ker_abelsCenterOne_le_ker_abelsCenterInvP ρ)
  have hrn₁ := (((ρ (abelsCenterInvP p)).1 - 1).mulVecLin).finrank_range_add_finrank_ker
  have hrn₀ := (((ρ (abelsCenterOne p)).1 - 1).mulVecLin).finrank_range_add_finrank_ker
  change Module.finrank K ↥(LinearMap.range (((ρ (abelsCenterInvP p)).1 - 1).mulVecLin)) ≤
    Module.finrank K ↥(LinearMap.range (((ρ (abelsCenterOne p)).1 - 1).mulVecLin))
  omega

/-- **Mal'cev Linear-Representation Normalized Rank Inequality**: for every field `K`, dimension
`m : ℕ`, and group homomorphism `ρ : AbelsGroup p →* GL (Fin m) K`,
`((ρ (abelsCenterInvP p)).1 - 1).normRank ≤ ((ρ (abelsCenterOne p)).1 - 1).normRank`. -/
theorem normRank_abelsCenterInvP_sub_one_le {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] {m : ℕ}
    (ρ : AbelsGroup p →* GL (Fin m) K) :
    ((ρ (abelsCenterInvP p)).1 - 1).normRank ≤ ((ρ (abelsCenterOne p)).1 - 1).normRank := by
  rw [Matrix.normRank_def, Matrix.normRank_def]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (rank_abelsCenterInvP_sub_one_le ρ)) (Nat.cast_nonneg m)

end ResidualFinitenessAndMalcev

end Papers.arxiv_2602_05039
