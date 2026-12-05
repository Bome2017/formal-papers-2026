module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaim Goodman-Strauss, Eugene Sargent, "The
   {\em 4DLO} and other tubing models of $S^3$ symmetry", arXiv:2602.06095 (v2),
   https://arxiv.org/abs/2602.06095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06095.HopfRails
public import Papers.arxiv_2602_06095.RegularPolytope

import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conway–Smith Two-Sided $S^3$ Symmetry Groups and Mirror Extensions

This module builds on `Papers.«arxiv-2602.06095».HopfRails` and
`Papers.«arxiv-2602.06095».RegularPolytope` to formalize the Conway–Smith two-sided quaternionic
symmetry groups $\pm[A \times B] \le \mathrm{SO}(4)$ and orientation-reversing mirror extensions
$\pm[A \times A] \cdot 2 \le \mathrm{O}(4)$, together with the binary polyhedral subgroups
$T^* = V_{24}$ and $O^* = V_{48}$, the 3D groups $T$ and $O$, and the symmetry groups
$\pm[O \times O]$ (order $1152$), $\pm[O \times O] \cdot 2$ (order $2304$), and $\pm[T \times T]$
(order $288$) acting on $V_{48}$ under standard Lean axioms. Subgroups of index $2$ and $6$
($\pm\frac{1}{2}[O \times O]$, $\pm\frac{1}{6}[O \times O]$) and cyclic rail models
($\pm[C_2 \times C_{11}]$, $\pm[T \times C_6]$) are formalized in
`Papers.«arxiv-2602.06095».PolytopeSymmetries`.

## Main declarations

* `Papers.«arxiv-2602.06095».bimulIsom`, `Papers.«arxiv-2602.06095».bimulSO4`,
  `Papers.«arxiv-2602.06095».bimulSO4_eq_one_iff`, `Papers.«arxiv-2602.06095».conwaySmithGroup`,
  `Papers.«arxiv-2602.06095».card_conwaySmithGroup`: two-sided action $x \mapsto a x b$ with kernel
  $\{(1, 1), (-1, -1)\}$ and Conway–Smith groups $\pm[A \times B]$ of cardinality $2 |A| |B|$.
* `Papers.«arxiv-2602.06095».quatConjIsom4D`, `Papers.«arxiv-2602.06095».conjBimulIsom`,
  `Papers.«arxiv-2602.06095».conwaySmithExtendedGroup`,
  `Papers.«arxiv-2602.06095».card_conwaySmithExtendedGroup`: mirror-reflection symmetries
  $x \mapsto p \overline{x} q$ ($\overline{x} = 2\,\mathrm{re}(x) - x$) of determinant $-1$ and
  index-2 extended groups $\pm[A \times A] \cdot 2$ of cardinality $4 |A|^2$.
* `Papers.«arxiv-2602.06095».v24Unit`, `Papers.«arxiv-2602.06095».v48Unit`,
  `Papers.«arxiv-2602.06095».tetrahedralSO3`, `Papers.«arxiv-2602.06095».octahedralSO3`,
  `Papers.«arxiv-2602.06095».conwaySmith_octahedral_preserves_and_transitive_v48`: binary
  polyhedral subgroups $T^*$, $O^*$, 3D groups $T$, $O$, and transitivity/invariance of
  $\pm[O \times O]$ and $\pm[O \times O] \cdot 2$ on $V_{48} = V_{24} \cup V_{24}'$.

## Source correspondence

* `4DLO_bridges.tex`, lines 238–260 in `arXiv:2602.06095v1`.

-/

public section

open Finset MulOpposite
open scoped Quaternion InnerProductSpace Pointwise

namespace Papers.arxiv_2602_06095

/-! ### Two-Sided Quaternionic Action `bimulSO4` and Conway–Smith Groups `±[A × B]` -/

/-- Two-sided multiplication $x \mapsto a x b$ by unit quaternions `a, b : unitary ℍ` as a linear
isometric equivalence of $\mathbb{H}$. -/
noncomputable def bimulIsom (a b : unitary ℍ) : ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun x := (a : ℍ) * x * (b : ℍ)
  map_add' x y := by rw [mul_add, add_mul]
  map_smul' c x := by simp
  invFun x := star (a : ℍ) * x * star (b : ℍ)
  left_inv x := by
    dsimp only
    calc
      star (a : ℍ) * ((a : ℍ) * x * (b : ℍ)) * star (b : ℍ)
          = (star (a : ℍ) * (a : ℍ)) * x * ((b : ℍ) * star (b : ℍ)) := by simp only [mul_assoc]
      _ = x := by
          rw [Unitary.star_mul_self_of_mem a.2, Unitary.mul_star_self_of_mem b.2, one_mul, mul_one]
  right_inv x := by
    dsimp only
    calc
      (a : ℍ) * (star (a : ℍ) * x * star (b : ℍ)) * (b : ℍ)
          = ((a : ℍ) * star (a : ℍ)) * x * (star (b : ℍ) * (b : ℍ)) := by simp only [mul_assoc]
      _ = x := by
          rw [Unitary.mul_star_self_of_mem a.2, Unitary.star_mul_self_of_mem b.2, one_mul, mul_one]
  norm_map' x := by
    change ‖(a : ℍ) * x * (b : ℍ)‖ = ‖x‖
    rw [norm_mul, norm_mul, norm_coe_unitary, norm_coe_unitary, one_mul, mul_one]

@[simp, grind =] theorem bimulIsom_apply (a b : unitary ℍ) (x : ℍ) :
    bimulIsom a b x = (a : ℍ) * x * (b : ℍ) := by rfl

@[simp, grind =] theorem bimulIsom_symm_apply (a b : unitary ℍ) (x : ℍ) :
    (bimulIsom a b).symm x = star (a : ℍ) * x * star (b : ℍ) := by rfl

/-- Decomposition of `bimulIsom a b` as right multiplication by `b` followed by left
multiplication by `a`. -/
theorem bimulIsom_eq_rightMulIsom_trans_leftMulIsom (a b : unitary ℍ) :
    bimulIsom a b = (rightMulIsom b).trans (leftMulIsom a) := by
  apply LinearIsometryEquiv.ext; intro x
  simp [mul_assoc]

/-- The two-sided action homomorphism $\mathrm{unitary}(\mathbb{H}) \times
\mathrm{unitary}(\mathbb{H})^{\mathrm{op}} \to^* \mathrm{SO}(4)$ given by $(a, \mathrm{op}\ b)
\mapsto (x \mapsto a x b)$. -/
noncomputable def bimulSO4 : unitary ℍ × (unitary ℍ)ᵐᵒᵖ →* SO4 where
  toFun p := leftMulSO4 p.1 * rightMulSO4 p.2
  map_one' := by simp
  map_mul' p q := by
    rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩
    induction b₁ using MulOpposite.rec' with | h b₁ =>
    induction b₂ using MulOpposite.rec' with | h b₂ =>
    rw [Prod.mk_mul_mk, map_mul, map_mul]
    have hcomm : leftMulSO4 a₂ * rightMulSO4 (op b₁) = rightMulSO4 (op b₁) * leftMulSO4 a₂ := by
      apply Subtype.ext; apply LinearIsometryEquiv.ext; intro x
      simp [mul_assoc]
    calc
      leftMulSO4 a₁ * leftMulSO4 a₂ * (rightMulSO4 (op b₁) * rightMulSO4 (op b₂))
          = leftMulSO4 a₁ * (leftMulSO4 a₂ * rightMulSO4 (op b₁)) * rightMulSO4 (op b₂) := by
              simp only [mul_assoc]
      _ = leftMulSO4 a₁ * (rightMulSO4 (op b₁) * leftMulSO4 a₂) * rightMulSO4 (op b₂) := by
              rw [hcomm]
      _ = (leftMulSO4 a₁ * rightMulSO4 (op b₁)) * (leftMulSO4 a₂ * rightMulSO4 (op b₂)) := by
              simp only [mul_assoc]

@[simp, grind =] theorem coe_bimulSO4_apply (a b : unitary ℍ) (x : ℍ) :
    ((bimulSO4 (a, op b) : SO4) : ℍ ≃ₗᵢ[ℝ] ℍ) x = (a : ℍ) * x * (b : ℍ) := by
  simp [bimulSO4, mul_assoc]

theorem coe_bimulSO4_eq_bimulIsom (a b : unitary ℍ) :
    ((bimulSO4 (a, op b) : SO4) : ℍ ≃ₗᵢ[ℝ] ℍ) = bimulIsom a b := by
  apply LinearIsometryEquiv.ext; intro x; simp

/-- Decomposition $r x p = (r p)(p^{-1} x p)$ expressing any two-sided action as a 3D rotation
fixing $1$ followed by a left translation. -/
theorem bimul_eq_leftMul_conjRight (r p : unitary ℍ) (x : ℍ) :
    (r : ℍ) * x * (p : ℍ) = ((r * p : unitary ℍ) : ℍ) * ((p : ℍ)⁻¹ * x * (p : ℍ)) := by
  have hp0 : (p : ℍ) ≠ 0 := by intro h; have hn := norm_coe_unitary p; simp [h] at hn
  calc
    (r : ℍ) * x * (p : ℍ)
        = (r : ℍ) * ((p : ℍ) * (p : ℍ)⁻¹) * x * (p : ℍ) := by
            rw [mul_inv_cancel₀ hp0, mul_one]
    _ = ((r * p : unitary ℍ) : ℍ) * ((p : ℍ)⁻¹ * x * (p : ℍ)) := by
            simp [mul_assoc]

/-- The kernel of `bimulSO4` consists precisely of $\{(1, 1), (-1, -1)\}$. -/
theorem bimulSO4_eq_one_iff (a b : unitary ℍ) :
    bimulSO4 (a, op b) = 1 ↔ ((a : ℍ) = 1 ∧ (b : ℍ) = 1) ∨ ((a : ℍ) = -1 ∧ (b : ℍ) = -1) := by
  constructor
  · intro h
    have happ (x : ℍ) : (a : ℍ) * x * (b : ℍ) = x := by
      simpa using congrArg (fun g : SO4 => g.1 x) h
    have hab1 : (a : ℍ) * (b : ℍ) = 1 := by simpa using happ 1
    have hb_eq : (b : ℍ) = star (a : ℍ) := by
      calc
        (b : ℍ) = (star (a : ℍ) * (a : ℍ)) * (b : ℍ) := by
            rw [Unitary.star_mul_self_of_mem a.2, one_mul]
        _ = star (a : ℍ) * ((a : ℍ) * (b : ℍ)) := by rw [mul_assoc]
        _ = star (a : ℍ) := by rw [hab1, mul_one]
    have hso3 : quatToSO3 a = 1 := by
      apply Subtype.ext; apply LinearIsometryEquiv.ext; intro v
      have hc := coe_imToEuclidean3_symm_quatConjIsom3D a v
      have hfix : (a : ℍ) * ((imToEuclidean3.symm v : imaginaryQuaternions) : ℍ) * star (a : ℍ) =
          ((imToEuclidean3.symm v : imaginaryQuaternions) : ℍ) := by
        rw [← hb_eq]; exact happ _
      rw [hfix] at hc
      have hsub : ((imToEuclidean3.symm ((quatToSO3 a).1 v) : imaginaryQuaternions) : ℍ) =
          ((imToEuclidean3.symm ((1 : SO3).1 v) : imaginaryQuaternions) : ℍ) := by
        rw [coe_quatToSO3, hc]; rfl
      exact imToEuclidean3.symm.injective (Subtype.ext hsub)
    rcases (quatToSO3_eq_one_iff a).mp hso3 with ha1 | ham1
    · left; refine ⟨ha1, ?_⟩; rw [hb_eq, ha1, star_one]
    · right; refine ⟨ham1, ?_⟩; rw [hb_eq, ham1, star_neg, star_one]
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · apply Subtype.ext; apply LinearIsometryEquiv.ext; intro x; simp [ha, hb]
    · apply Subtype.ext; apply LinearIsometryEquiv.ext; intro x; simp [ha, hb]

/-- The Conway–Smith group $\pm[A \times B] \le \mathrm{SO}(4)$ generated by left actions from
$A^*$ and right actions from $B^*$. -/
noncomputable def conwaySmithGroup (A B : Subgroup SO3) : Subgroup SO4 :=
  ((binaryLift A).prod (binaryLift B).op).map bimulSO4

theorem conwaySmithGroup_def (A B : Subgroup SO3) :
    conwaySmithGroup A B = ((binaryLift A).prod (binaryLift B).op).map bimulSO4 := by rfl

@[simp, grind =] theorem mem_conwaySmithGroup_iff {A B : Subgroup SO3} {g : SO4} :
    g ∈ conwaySmithGroup A B ↔
      ∃ (a b : unitary ℍ), a ∈ binaryLift A ∧ b ∈ binaryLift B ∧ bimulSO4 (a, op b) = g := by
  simp only [conwaySmithGroup_def, Subgroup.mem_map, Subgroup.mem_prod, Subgroup.mem_op]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    induction b using MulOpposite.rec' with | h b =>
    exact ⟨a, b, ha, hb, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨(a, op b), ⟨ha, hb⟩, rfl⟩

/-- Every Conway–Smith group $\pm[A \times B]$ has cardinality $2 |A| |B|$. -/
theorem card_conwaySmithGroup (A B : Subgroup SO3) :
    Nat.card (conwaySmithGroup A B) = 2 * Nat.card A * Nat.card B := by
  classical
  by_cases hfinA : Finite A
  · by_cases hfinB : Finite B
    · have hfinLA : Finite (binaryLift A) := finite_binaryLift A
      have hfinLB : Finite (binaryLift B) := finite_binaryLift B
      let P : Subgroup (unitary ℍ × (unitary ℍ)ᵐᵒᵖ) := (binaryLift A).prod (binaryLift B).op
      let ψ : P →* conwaySmithGroup A B :=
        (bimulSO4.comp P.subtype).codRestrict (conwaySmithGroup A B) fun x =>
          Subgroup.mem_map.mpr ⟨x.1, x.2, rfl⟩
      have hψ_surj : Function.Surjective ψ := by
        rintro ⟨g, hg⟩
        rcases Subgroup.mem_map.mp hg with ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
      have h1_ne_neg1 : (1 : ℍ) ≠ -1 := by
        intro hc; have hre := congrArg (fun q : ℍ => q.re) hc; norm_num at hre
      let negPair : P :=
        ⟨(-1, op (-1)), ⟨neg_one_mem_binaryLift A, neg_one_mem_binaryLift B⟩⟩
      let negKer : ψ.ker :=
        ⟨negPair, by
          apply Subtype.ext
          exact (bimulSO4_eq_one_iff (-1) (-1)).mpr (Or.inr ⟨rfl, rfl⟩)⟩
      have hker_equiv : ψ.ker ≃ Bool :=
        { toFun := fun x => decide ((x.1.1.1 : ℍ) = -1)
          invFun := fun b => if b then negKer else 1
          left_inv := fun x => by
            dsimp only
            have hx : bimulSO4 x.1.1 = 1 := congrArg Subtype.val x.2
            rcases x with ⟨⟨⟨a, b⟩, hp⟩, _⟩
            induction b using MulOpposite.rec' with | h b =>
            rcases (bimulSO4_eq_one_iff a b).mp hx with ⟨ha1, hb1⟩ | ⟨ham1, hbm1⟩
            · have hne : (a : ℍ) ≠ -1 := by rw [ha1]; exact h1_ne_neg1
              rw [decide_eq_false hne]; dsimp
              apply Subtype.ext; apply Subtype.ext
              exact Prod.ext (Subtype.ext ha1.symm)
                (MulOpposite.unop_injective (Subtype.ext hb1.symm))
            · rw [decide_eq_true ham1]; dsimp [negKer, negPair]
              apply Subtype.ext; apply Subtype.ext
              exact Prod.ext (Subtype.ext ham1.symm)
                (MulOpposite.unop_injective (Subtype.ext hbm1.symm))
          right_inv := fun b => by
            cases b
            · dsimp; exact decide_eq_false h1_ne_neg1
            · dsimp [negKer, negPair]; exact decide_eq_true rfl }
      have hcard_ker : Nat.card ψ.ker = 2 := by
        rw [Nat.card_congr hker_equiv]; simp
      have hcard_quot : Nat.card (P ⧸ ψ.ker) = Nat.card (conwaySmithGroup A B) :=
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv
      have hcard_P : Nat.card P = 2 * (2 * Nat.card A * Nat.card B) := by
        have hop_equiv : ((binaryLift B).op : Subgroup (unitary ℍ)ᵐᵒᵖ) ≃ binaryLift B :=
          { toFun := fun x => ⟨MulOpposite.unop x.1, x.2⟩
            invFun := fun x => ⟨op x.1, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hprod_equiv : P ≃ binaryLift A × (binaryLift B).op :=
          Subgroup.prodEquiv (binaryLift A) (binaryLift B).op
        rw [Nat.card_congr hprod_equiv, Nat.card_prod, Nat.card_congr hop_equiv,
          card_binaryLift, card_binaryLift]
        ring
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
      rw [hcard_P, hcard_quot, hcard_ker] at hlag
      omega
    · have hinfB : Infinite B := not_finite_iff_infinite.mp hfinB
      have hinfLB : Infinite (binaryLift B) := by
        have hsurj : Function.Surjective (fun r : binaryLift B =>
            (⟨quatToSO3 r.1, mem_binaryLift_iff.mp r.2⟩ : B)) := by
          rintro ⟨g, hg⟩
          obtain ⟨r, rfl⟩ := quatToSO3_surjective g
          exact ⟨⟨r, mem_binaryLift_iff.mpr hg⟩, rfl⟩
        exact Infinite.of_surjective _ hsurj
      let injB : binaryLift B → conwaySmithGroup A B := fun b =>
        ⟨bimulSO4 (1, op b.1), mem_conwaySmithGroup_iff.mpr
          ⟨1, b.1, (binaryLift A).one_mem, b.2, rfl⟩⟩
      have hinjB : Function.Injective injB := by
        intro b₁ b₂ h
        have h1 : bimulSO4 (1, op (b₂.1⁻¹ * b₁.1)) = 1 := by
          have heq : bimulSO4 (1, op b₁.1) = bimulSO4 (1, op b₂.1) := congrArg Subtype.val h
          have hmul : ((1, op b₁.1) : unitary ℍ × (unitary ℍ)ᵐᵒᵖ) * (1, op b₂.1)⁻¹ =
              (1, op (b₂.1⁻¹ * b₁.1)) := by
            exact Prod.ext (by simp) (by simp [op_mul])
          rw [← hmul, map_mul, map_inv, heq, mul_inv_cancel]
        rcases (bimulSO4_eq_one_iff 1 (b₂.1⁻¹ * b₁.1)).mp h1 with ⟨_, hb1⟩ | ⟨ha1, _⟩
        · apply Subtype.ext; exact (inv_mul_eq_one.mp (Subtype.ext hb1)).symm
        · exfalso; have hre := congrArg (fun q : ℍ => q.re) ha1; norm_num at hre
      have hinfCS : Infinite (conwaySmithGroup A B) := Infinite.of_injective injB hinjB
      rw [Nat.card_eq_zero_of_infinite (α := conwaySmithGroup A B),
        Nat.card_eq_zero_of_infinite (α := B)]
      simp
  · have hinfA : Infinite A := not_finite_iff_infinite.mp hfinA
    have hinfLA : Infinite (binaryLift A) := by
      have hsurj : Function.Surjective (fun r : binaryLift A =>
          (⟨quatToSO3 r.1, mem_binaryLift_iff.mp r.2⟩ : A)) := by
        rintro ⟨g, hg⟩
        obtain ⟨r, rfl⟩ := quatToSO3_surjective g
        exact ⟨⟨r, mem_binaryLift_iff.mpr hg⟩, rfl⟩
      exact Infinite.of_surjective _ hsurj
    let injA : binaryLift A → conwaySmithGroup A B := fun a =>
      ⟨bimulSO4 (a.1, op 1), mem_conwaySmithGroup_iff.mpr
        ⟨a.1, 1, a.2, (binaryLift B).one_mem, rfl⟩⟩
    have hinjA : Function.Injective injA := by
      intro a₁ a₂ h
      have h1 : bimulSO4 (a₁.1 * a₂.1⁻¹, op 1) = 1 := by
        have heq : bimulSO4 (a₁.1, op 1) = bimulSO4 (a₂.1, op 1) := congrArg Subtype.val h
        have hmul : ((a₁.1, op 1) : unitary ℍ × (unitary ℍ)ᵐᵒᵖ) * (a₂.1, op 1)⁻¹ =
            (a₁.1 * a₂.1⁻¹, op 1) := by ext <;> simp
        rw [← hmul, map_mul, map_inv, heq, mul_inv_cancel]
      rcases (bimulSO4_eq_one_iff (a₁.1 * a₂.1⁻¹) 1).mp h1 with ⟨ha1, _⟩ | ⟨_, hb1⟩
      · apply Subtype.ext; exact mul_inv_eq_one.mp (Subtype.ext ha1)
      · exfalso; have hre := congrArg (fun q : ℍ => q.re) hb1; norm_num at hre
    have hinfCS : Infinite (conwaySmithGroup A B) := Infinite.of_injective injA hinjA
    rw [Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite]; simp

instance finite_conwaySmithGroup (A B : Subgroup SO3) [Finite A] [Finite B] :
    Finite (conwaySmithGroup A B) := by
  have hposA : 0 < Nat.card A := Nat.card_pos
  have hposB : 0 < Nat.card B := Nat.card_pos
  exact Nat.finite_of_card_ne_zero (by rw [card_conwaySmithGroup]; positivity)

/-! ### Mirror-Reflection Symmetries `conjBimulIsom` and Extended Groups `±[A × A] · 2` -/

/-- Quaternionic conjugation $x \mapsto \overline{x} = 2\,\mathrm{re}(x) - x$ as an
orientation-reversing linear isometric equivalence of $\mathbb{H}$. -/
noncomputable def quatConjIsom4D : ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun x := star x
  map_add' := star_add
  map_smul' c x := by simp
  invFun x := star x
  left_inv := star_star
  right_inv := star_star
  norm_map' := Quaternion.norm_star

@[simp, grind =] theorem quatConjIsom4D_apply (x : ℍ) : quatConjIsom4D x = star x := by rfl

@[simp, grind =] theorem quatConjIsom4D_symm_apply (x : ℍ) :
    quatConjIsom4D.symm x = star x := by rfl

/-- Explicit real-part reflection formula $\overline{x} = 2\,\mathrm{re}(x) - x$ for
`quatConjIsom4D`. -/
theorem quatConjIsom4D_apply_eq_two_mul_re_sub (x : ℍ) :
    quatConjIsom4D x = ((2 * x.re : ℝ) : ℍ) - x :=
  star_eq_two_mul_re_sub x

/-- Quaternionic conjugation `quatConjIsom4D` is orientation-reversing ($\det = -1$). -/
theorem det_quatConjIsom4D : LinearMap.det quatConjIsom4D.toLinearMap = -1 := by
  let b := QuaternionAlgebra.basisOneIJK (-1 : ℝ) (0 : ℝ) (-1 : ℝ)
  rw [← LinearMap.det_toMatrix b]
  have hMeq : LinearMap.toMatrix b b quatConjIsom4D.toLinearMap =
      !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [b, LinearMap.toMatrix_apply, QuaternionAlgebra.basisOneIJK]
  rw [hMeq, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  dsimp [Fin.succAbove]
  norm_num

/-- Orientation-reversing mirror-reflection symmetry $x \mapsto p \overline{x} q$ on $\mathbb{H}$
associated to `p, q : unitary ℍ`, with inverse $x \mapsto q \overline{x} p$. -/
noncomputable def conjBimulIsom (p q : unitary ℍ) : ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun x := (p : ℍ) * star x * (q : ℍ)
  map_add' x y := by rw [star_add, mul_add, add_mul]
  map_smul' c x := by simp
  invFun x := (q : ℍ) * star x * (p : ℍ)
  left_inv x := by
    dsimp only
    rw [star_mul, star_mul, star_star, ← mul_assoc (q : ℍ),
      Unitary.mul_star_self_of_mem q.2, one_mul, mul_assoc x,
      Unitary.star_mul_self_of_mem p.2, mul_one]
  right_inv x := by
    dsimp only
    rw [star_mul, star_mul, star_star, ← mul_assoc (p : ℍ),
      Unitary.mul_star_self_of_mem p.2, one_mul, mul_assoc x,
      Unitary.star_mul_self_of_mem q.2, mul_one]
  norm_map' x := by
    change ‖(p : ℍ) * star x * (q : ℍ)‖ = ‖x‖
    rw [norm_mul, norm_mul, Quaternion.norm_star, norm_coe_unitary, norm_coe_unitary,
      one_mul, mul_one]

@[simp, grind =] theorem conjBimulIsom_apply (p q : unitary ℍ) (x : ℍ) :
    conjBimulIsom p q x = (p : ℍ) * star x * (q : ℍ) := by rfl

@[simp, grind =] theorem conjBimulIsom_symm_apply (p q : unitary ℍ) (x : ℍ) :
    (conjBimulIsom p q).symm x = (q : ℍ) * star x * (p : ℍ) := by rfl

/-- Coordinate-free formula `conjBimulIsom p q x = p * (2 re(x) - x) * q`. -/
theorem conjBimulIsom_apply_eq_two_mul_re_sub (p q : unitary ℍ) (x : ℍ) :
    conjBimulIsom p q x = (p : ℍ) * (((2 * x.re : ℝ) : ℍ) - x) * (q : ℍ) := by
  rw [conjBimulIsom_apply, star_eq_two_mul_re_sub]

/-- Factorization `conjBimulIsom p q = quatConjIsom4D.trans (bimulIsom p q)`. -/
theorem conjBimulIsom_eq_trans (p q : unitary ℍ) :
    conjBimulIsom p q = quatConjIsom4D.trans (bimulIsom p q) := by
  apply LinearIsometryEquiv.ext; intro x; rfl

/-- Every mirror symmetry `conjBimulIsom p q` is orientation-reversing ($\det = -1$). -/
theorem det_conjBimulIsom (p q : unitary ℍ) :
    LinearMap.det (conjBimulIsom p q).toLinearMap = -1 := by
  rw [conjBimulIsom_eq_trans]
  change LinearMap.det ((bimulIsom p q).toLinearMap.comp quatConjIsom4D.toLinearMap) = -1
  have hdet_bimul : LinearMap.det (bimulIsom p q).toLinearMap = 1 := by
    rw [← coe_bimulSO4_eq_bimulIsom]
    exact mem_specialOrthogonalGroup_iff.mp (bimulSO4 (p, op q)).2
  rw [LinearMap.det_comp, hdet_bimul, det_quatConjIsom4D, one_mul]

/-- The extended Conway–Smith group $\pm[A \times A] \cdot 2 \le \mathrm{O}(4)$ adjoining mirror
reflections $x \mapsto p \overline{x} q$ ($p, q \in A^*$) to $\pm[A \times A]$. -/
noncomputable def conwaySmithExtendedGroup (A : Subgroup SO3) : Subgroup (ℍ ≃ₗᵢ[ℝ] ℍ) where
  carrier := {g | g ∈ (conwaySmithGroup A A).map SO4.subtype ∨
    ∃ (p q : unitary ℍ), p ∈ binaryLift A ∧ q ∈ binaryLift A ∧ conjBimulIsom p q = g}
  one_mem' := Or.inl (Subgroup.one_mem _)
  mul_mem' {g₁ g₂} h₁ h₂ := by
    rcases h₁ with hrot₁ | ⟨p₁, q₁, hp₁, hq₁, rfl⟩ <;>
      rcases h₂ with hrot₂ | ⟨p₂, q₂, hp₂, hq₂, rfl⟩
    · exact Or.inl (((conwaySmithGroup A A).map SO4.subtype).mul_mem hrot₁ hrot₂)
    · right
      rcases Subgroup.mem_map.mp hrot₁ with ⟨s₁, hs₁, rfl⟩
      rcases mem_conwaySmithGroup_iff.mp hs₁ with ⟨a, b, ha, hb, rfl⟩
      refine ⟨a * p₂, q₂ * b, (binaryLift A).mul_mem ha hp₂, (binaryLift A).mul_mem hq₂ hb, ?_⟩
      apply LinearIsometryEquiv.ext; intro x
      simp [mul_assoc]
    · right
      rcases Subgroup.mem_map.mp hrot₂ with ⟨s₂, hs₂, rfl⟩
      rcases mem_conwaySmithGroup_iff.mp hs₂ with ⟨a, b, ha, hb, rfl⟩
      refine ⟨p₁ * b⁻¹, a⁻¹ * q₁,
        (binaryLift A).mul_mem hp₁ ((binaryLift A).inv_mem hb),
        (binaryLift A).mul_mem ((binaryLift A).inv_mem ha) hq₁, ?_⟩
      apply LinearIsometryEquiv.ext; intro x
      simp [star_mul, mul_assoc]
    · left
      refine Subgroup.mem_map.mpr ⟨bimulSO4 (p₁ * q₂⁻¹, op (p₂⁻¹ * q₁)),
        mem_conwaySmithGroup_iff.mpr ⟨p₁ * q₂⁻¹, p₂⁻¹ * q₁,
          (binaryLift A).mul_mem hp₁ ((binaryLift A).inv_mem hq₂),
          (binaryLift A).mul_mem ((binaryLift A).inv_mem hp₂) hq₁, rfl⟩, ?_⟩
      apply LinearIsometryEquiv.ext; intro x
      change ((bimulSO4 (p₁ * q₂⁻¹, op (p₂⁻¹ * q₁)) : SO4) : ℍ ≃ₗᵢ[ℝ] ℍ) x =
        conjBimulIsom p₁ q₁ (conjBimulIsom p₂ q₂ x)
      simp only [coe_bimulSO4_apply, conjBimulIsom_apply, Submonoid.coe_mul, coe_inv_unitary,
        star_mul, star_star, mul_assoc]
  inv_mem' {g} hg := by
    rcases hg with hrot | ⟨p, q, hp, hq, rfl⟩
    · exact Or.inl (((conwaySmithGroup A A).map SO4.subtype).inv_mem hrot)
    · right
      refine ⟨q, p, hq, hp, ?_⟩
      apply LinearIsometryEquiv.ext; intro x; rfl

@[simp, grind =] theorem mem_conwaySmithExtendedGroup_iff {A : Subgroup SO3} {g : ℍ ≃ₗᵢ[ℝ] ℍ} :
    g ∈ conwaySmithExtendedGroup A ↔
      g ∈ (conwaySmithGroup A A).map SO4.subtype ∨
        ∃ (p q : unitary ℍ), p ∈ binaryLift A ∧ q ∈ binaryLift A ∧ conjBimulIsom p q = g := by
  rfl

theorem conwaySmithExtendedGroup_def (A : Subgroup SO3) :
    conwaySmithExtendedGroup A =
      {carrier := {g | g ∈ (conwaySmithGroup A A).map SO4.subtype ∨
        ∃ (p q : unitary ℍ), p ∈ binaryLift A ∧ q ∈ binaryLift A ∧ conjBimulIsom p q = g},
       one_mem' := Or.inl (Subgroup.one_mem _),
       mul_mem' := fun h₁ h₂ => mem_conwaySmithExtendedGroup_iff.mp
         ((conwaySmithExtendedGroup A).mul_mem
           (mem_conwaySmithExtendedGroup_iff.mpr h₁)
           (mem_conwaySmithExtendedGroup_iff.mpr h₂)),
       inv_mem' := fun hg => mem_conwaySmithExtendedGroup_iff.mp
         ((conwaySmithExtendedGroup A).inv_mem
           (mem_conwaySmithExtendedGroup_iff.mpr hg))} := by
  ext g; rfl

/-- `±[A × A]` embeds as an index-2 normal subgroup of `±[A × A] · 2`, giving cardinality
$4 |A|^2$. -/
theorem card_conwaySmithExtendedGroup (A : Subgroup SO3) :
    Nat.card (conwaySmithExtendedGroup A) = 4 * Nat.card A * Nat.card A := by
  classical
  let rotSub : Subgroup (conwaySmithExtendedGroup A) :=
    ((conwaySmithGroup A A).map SO4.subtype).subgroupOf (conwaySmithExtendedGroup A)
  have hrot_card : Nat.card rotSub = 2 * Nat.card A * Nat.card A := by
    have heq : rotSub ≃ conwaySmithGroup A A :=
      { toFun := fun x =>
          let hs := Subgroup.mem_map.mp x.2
          ⟨⟨x.1.1, by
            have hs1 : (Classical.choose hs).1 = x.1.1 := (Classical.choose_spec hs).2
            rw [← hs1]; exact (Classical.choose hs).2⟩, by
            have heq' : (⟨x.1.1, by
                have hs1 : (Classical.choose hs).1 = x.1.1 := (Classical.choose_spec hs).2
                rw [← hs1]; exact (Classical.choose hs).2⟩ : SO4) = Classical.choose hs :=
              Subtype.ext (Classical.choose_spec hs).2.symm
            rw [heq']; exact (Classical.choose_spec hs).1⟩
        invFun := fun s => ⟨⟨s.1.1, Or.inl (Subgroup.mem_map.mpr ⟨s, s.2, rfl⟩)⟩,
          Subgroup.mem_map.mpr ⟨s, s.2, rfl⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr heq, card_conwaySmithGroup]
  let conjElem : conwaySmithExtendedGroup A :=
    ⟨conjBimulIsom 1 1, Or.inr ⟨1, 1, (binaryLift A).one_mem, (binaryLift A).one_mem, rfl⟩⟩
  have hnot_mem : conjElem ∉ rotSub := by
    intro hmem
    rcases Subgroup.mem_map.mp hmem with ⟨s, _, hs⟩
    have hdet1 : LinearMap.det (SO4.subtype s).toLinearMap = 1 :=
      mem_specialOrthogonalGroup_iff.mp s.2
    have hdetm1 : LinearMap.det (conjBimulIsom 1 1).toLinearMap = -1 := det_conjBimulIsom 1 1
    rw [hs] at hdet1
    change LinearMap.det (conjBimulIsom 1 1).toLinearMap = 1 at hdet1
    linarith
  have hquot_equiv : (conwaySmithExtendedGroup A ⧸ rotSub) ≃ Bool :=
    { toFun := fun q => decide (Quotient.out q ∈ rotSub)
      invFun := fun b => if b then QuotientGroup.mk 1 else QuotientGroup.mk conjElem
      left_inv := fun q => by
        dsimp only
        have hrep : QuotientGroup.mk (Quotient.out q) = q := QuotientGroup.out_eq' q
        by_cases h : Quotient.out q ∈ rotSub
        · rw [decide_eq_true h]
          have h1 : QuotientGroup.mk (1 : conwaySmithExtendedGroup A) =
              QuotientGroup.mk (Quotient.out q) :=
            QuotientGroup.eq.mpr (by simpa using h)
          exact h1.trans hrep
        · rw [decide_eq_false h]
          have hcoset : conjElem⁻¹ * Quotient.out q ∈ rotSub := by
            rcases (Quotient.out q).2 with hrot | ⟨p, q', hp, hq', hpq⟩
            · exact False.elim (h hrot)
            · refine Subgroup.mem_map.mpr ⟨bimulSO4 (q'⁻¹, op p⁻¹),
                mem_conwaySmithGroup_iff.mpr ⟨q'⁻¹, p⁻¹,
                  (binaryLift A).inv_mem hq', (binaryLift A).inv_mem hp, rfl⟩, ?_⟩
              apply LinearIsometryEquiv.ext; intro x
              change (bimulSO4 (q'⁻¹, op p⁻¹) : ℍ ≃ₗᵢ[ℝ] ℍ) x =
                (conjBimulIsom 1 1).symm ((Quotient.out q).1 x)
              rw [← hpq]
              simp only [coe_bimulSO4_apply, conjBimulIsom_apply, conjBimulIsom_symm_apply,
                Submonoid.coe_one, coe_inv_unitary, one_mul, mul_one, star_mul, star_star,
                mul_assoc]
          have heq_mk : QuotientGroup.mk conjElem = QuotientGroup.mk (Quotient.out q) :=
            QuotientGroup.eq.mpr hcoset
          exact heq_mk.trans hrep
      right_inv := fun b => by
        cases b
        · dsimp
          have hnot : Quotient.out (QuotientGroup.mk (s := rotSub) conjElem) ∉ rotSub := by
            intro hin
            have heq : QuotientGroup.mk (s := rotSub)
                (Quotient.out (QuotientGroup.mk (s := rotSub) conjElem)) =
                QuotientGroup.mk (s := rotSub) 1 :=
              QuotientGroup.eq.mpr (by simpa using rotSub.inv_mem hin)
            rw [QuotientGroup.out_eq'] at heq
            have hmem : conjElem⁻¹ * 1 ∈ rotSub := QuotientGroup.eq.mp heq
            rw [mul_one, Subgroup.inv_mem_iff] at hmem
            exact hnot_mem hmem
          exact decide_eq_false hnot
        · dsimp
          have hin : Quotient.out (QuotientGroup.mk (s := rotSub) 1) ∈ rotSub := by
            have heq : QuotientGroup.mk (s := rotSub)
                (Quotient.out (QuotientGroup.mk (s := rotSub) 1)) =
                QuotientGroup.mk (s := rotSub) 1 :=
              QuotientGroup.out_eq' _
            have hmem : (Quotient.out (QuotientGroup.mk (s := rotSub) 1))⁻¹ * 1 ∈ rotSub :=
              QuotientGroup.eq.mp heq
            rwa [mul_one, Subgroup.inv_mem_iff] at hmem
          exact decide_eq_true hin }
  have hquot_card : Nat.card (conwaySmithExtendedGroup A ⧸ rotSub) = 2 := by
    rw [Nat.card_congr hquot_equiv]; simp
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup rotSub, hquot_card, hrot_card]
  ring

/-! ### Binary Polyhedral Subgroups $T^*, O^*$ and Specific 4D Symmetry Groups -/

/-- The 24-element binary tetrahedral subgroup $T^* = \{u \in \mathrm{unitary}(\mathbb{H}) \mid
(u : \mathbb{H}) \in V_{24}\}$. -/
noncomputable def v24Unit : Subgroup (unitary ℍ) where
  carrier := {u | (u : ℍ) ∈ v24}
  one_mem' := (mem_v24_iff 1).mpr (Or.inr one_mem_v8)
  mul_mem' ha hb := mul_mem_v24 ha hb
  inv_mem' {u} hu := by
    rw [Set.mem_ofPred_eq, coe_inv_unitary, star_mem_v24_iff]; exact hu

/-- The 48-element binary octahedral subgroup $O^* = \{u \in \mathrm{unitary}(\mathbb{H}) \mid
(u : \mathbb{H}) \in V_{48}\}$. -/
noncomputable def v48Unit : Subgroup (unitary ℍ) where
  carrier := {u | (u : ℍ) ∈ v48}
  one_mem' := (mem_v48_iff 1).mpr (Or.inl ((mem_v24_iff 1).mpr (Or.inr one_mem_v8)))
  mul_mem' ha hb := mul_mem_v48 ha hb
  inv_mem' {u} hu := by
    rw [Set.mem_ofPred_eq, coe_inv_unitary, star_mem_v48_iff]; exact hu

theorem v24Unit_def : v24Unit =
    {carrier := {u | (u : ℍ) ∈ v24},
     one_mem' := (mem_v24_iff 1).mpr (Or.inr one_mem_v8),
     mul_mem' := fun ha hb => mul_mem_v24 ha hb,
     inv_mem' := fun {u} hu => by
       rw [Set.mem_ofPred_eq, coe_inv_unitary, star_mem_v24_iff]; exact hu} := by rfl

theorem v48Unit_def : v48Unit =
    {carrier := {u | (u : ℍ) ∈ v48},
     one_mem' := (mem_v48_iff 1).mpr (Or.inl ((mem_v24_iff 1).mpr (Or.inr one_mem_v8))),
     mul_mem' := fun ha hb => mul_mem_v48 ha hb,
     inv_mem' := fun {u} hu => by
       rw [Set.mem_ofPred_eq, coe_inv_unitary, star_mem_v48_iff]; exact hu} := by rfl

@[simp, grind =] theorem mem_v24Unit_iff (u : unitary ℍ) : u ∈ v24Unit ↔ (u : ℍ) ∈ v24 := by rfl

@[simp, grind =] theorem mem_v48Unit_iff (u : unitary ℍ) : u ∈ v48Unit ↔ (u : ℍ) ∈ v48 := by rfl

theorem v24Unit_le_v48Unit : v24Unit ≤ v48Unit := fun u hu =>
  (mem_v48_iff (u : ℍ)).mpr (Or.inl hu)

theorem card_v24Unit : Nat.card v24Unit = 24 := by
  have heq : v24Unit ≃ v24 :=
    { toFun := fun u => ⟨(u.1 : ℍ), u.2⟩
      invFun := fun q => ⟨⟨q.1, (mem_unitary_quaternion_iff q.1).mpr
        (norm_eq_one_of_mem_v24 q.2)⟩, q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe, card_v24]

theorem card_v48Unit : Nat.card v48Unit = 48 := by
  have heq : v48Unit ≃ v48 :=
    { toFun := fun u => ⟨(u.1 : ℍ), u.2⟩
      invFun := fun q => ⟨⟨q.1, (mem_unitary_quaternion_iff q.1).mpr
        (norm_eq_one_of_mem_v48 q.2)⟩, q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe, card_v48]

/-- The 12-element chiral tetrahedral rotation group $T = \mathrm{quatToSO3}(V_{24}) \le
\mathrm{SO}(3)$. -/
noncomputable def tetrahedralSO3 : Subgroup SO3 :=
  v24Unit.map quatToSO3

/-- The 24-element chiral octahedral rotation group $O = \mathrm{quatToSO3}(V_{48}) \le
\mathrm{SO}(3)$. -/
noncomputable def octahedralSO3 : Subgroup SO3 :=
  v48Unit.map quatToSO3

theorem tetrahedralSO3_def : tetrahedralSO3 = v24Unit.map quatToSO3 := by rfl
theorem octahedralSO3_def : octahedralSO3 = v48Unit.map quatToSO3 := by rfl

@[simp, grind =] theorem binaryLift_tetrahedralSO3 : binaryLift tetrahedralSO3 = v24Unit := by
  ext r
  simp only [mem_binaryLift_iff, tetrahedralSO3_def, Subgroup.mem_map, mem_v24Unit_iff,
    quatToSO3_eq_iff]
  constructor
  · rintro ⟨u, hu, rfl | rfl⟩
    · exact hu
    · exact neg_mem_v24_iff.mp hu
  · intro hr
    exact ⟨r, hr, Or.inl rfl⟩

@[simp, grind =] theorem binaryLift_octahedralSO3 : binaryLift octahedralSO3 = v48Unit := by
  ext r
  simp only [mem_binaryLift_iff, octahedralSO3_def, Subgroup.mem_map, mem_v48Unit_iff,
    quatToSO3_eq_iff]
  constructor
  · rintro ⟨u, hu, rfl | rfl⟩
    · exact hu
    · exact neg_mem_v48_iff.mp hu
  · intro hr
    exact ⟨r, hr, Or.inl rfl⟩

@[simp, grind =] theorem card_tetrahedralSO3 : Nat.card tetrahedralSO3 = 12 := by
  have h := card_binaryLift tetrahedralSO3
  rw [binaryLift_tetrahedralSO3, card_v24Unit] at h
  omega

@[simp, grind =] theorem card_octahedralSO3 : Nat.card octahedralSO3 = 24 := by
  have h := card_binaryLift octahedralSO3
  rw [binaryLift_octahedralSO3, card_v48Unit] at h
  omega

/-- Cardinality of $\pm[O \times O]$ is $1152$. -/
theorem card_conwaySmith_octahedral :
    Nat.card (conwaySmithGroup octahedralSO3 octahedralSO3) = 1152 := by
  rw [card_conwaySmithGroup, card_octahedralSO3]

/-- Cardinality of $\pm[O \times O] \cdot 2$ is $2304$. -/
theorem card_conwaySmithExtended_octahedral :
    Nat.card (conwaySmithExtendedGroup octahedralSO3) = 2304 := by
  rw [card_conwaySmithExtendedGroup, card_octahedralSO3]

/-- Cardinality of $\pm[T \times T]$ is $288$. -/
theorem card_conwaySmith_tetrahedral :
    Nat.card (conwaySmithGroup tetrahedralSO3 tetrahedralSO3) = 288 := by
  rw [card_conwaySmithGroup, card_tetrahedralSO3]

/-- Both $\pm[O \times O]$ and $\pm[O \times O] \cdot 2$ preserve $V_{48} = V_{24} \cup V_{24}'$
and act transitively on it. -/
theorem conwaySmith_octahedral_preserves_and_transitive_v48 :
    (∀ g ∈ conwaySmithGroup octahedralSO3 octahedralSO3, ∀ x ∈ v48, g.1 x ∈ v48) ∧
    (∀ g ∈ conwaySmithExtendedGroup octahedralSO3, ∀ x ∈ v48, g x ∈ v48) ∧
    (∀ x ∈ v48, ∀ y ∈ v48, ∃ g ∈ conwaySmithGroup octahedralSO3 octahedralSO3, g.1 x = y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg x hx
    rcases mem_conwaySmithGroup_iff.mp hg with ⟨a, b, ha, hb, rfl⟩
    rw [binaryLift_octahedralSO3, mem_v48Unit_iff] at ha hb
    simpa using mul_mem_v48 (mul_mem_v48 ha hx) hb
  · intro g hg x hx
    rcases mem_conwaySmithExtendedGroup_iff.mp hg with hrot | ⟨p, q, hp, hq, rfl⟩
    · rcases Subgroup.mem_map.mp hrot with ⟨s, hs, rfl⟩
      rcases mem_conwaySmithGroup_iff.mp hs with ⟨a, b, ha, hb, rfl⟩
      rw [binaryLift_octahedralSO3, mem_v48Unit_iff] at ha hb
      simpa using mul_mem_v48 (mul_mem_v48 ha hx) hb
    · rw [binaryLift_octahedralSO3, mem_v48Unit_iff] at hp hq
      simpa using mul_mem_v48 (mul_mem_v48 hp (star_mem_v48_iff.mpr hx)) hq
  · intro x hx y hy
    let u : unitary ℍ := ⟨y * star x, (mem_unitary_quaternion_iff _).mpr
      (by rw [norm_mul, Quaternion.norm_star, norm_eq_one_of_mem_v48 hy,
        norm_eq_one_of_mem_v48 hx, mul_one])⟩
    have hu : u ∈ binaryLift octahedralSO3 := by
      rw [binaryLift_octahedralSO3, mem_v48Unit_iff]
      exact mul_mem_v48 hy (star_mem_v48_iff.mpr hx)
    refine ⟨bimulSO4 (u, op 1), mem_conwaySmithGroup_iff.mpr
      ⟨u, 1, hu, (binaryLift octahedralSO3).one_mem, rfl⟩, ?_⟩
    simp only [coe_bimulSO4_apply, Submonoid.coe_one, mul_one, u]
    calc
      y * star x * x = y * (star x * x) := by rw [mul_assoc]
      _ = y := by rw [Quaternion.star_mul_self, normSq_eq_one_of_mem_v48 hx,
        Quaternion.coe_one, mul_one]


end Papers.arxiv_2602_06095
