module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas P. Braun, Oscar Lewis, Matteo
   Sacchi, Sakura Schafer-Nameki, "$G_2$-Manifolds from 4d $\mathcal{N}=1$ Quivers",
   arXiv:2608.21238 (v1), https://arxiv.org/abs/2608.21238v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Group
public import Papers.arxiv_2608_21238.Lattice

/-!
# Domain-Wall Automorphisms $\mu_s$ and $\mu_{t,\mathbf{n}}$

Formalizes the domain-wall and mixed-gluing automorphisms of Braun, Lewis, Sacchi, and
Schäfer-Nameki, *$G_2$-Manifolds from 4d $\mathcal{N}=1$ Quivers* (`arXiv:2608.21238v1`,
Sections 4.4, 5.5, and Appendix C) under standard Lean axioms:

- Even binary octets $\mathcal{S} \subset (\mathrm{Fin}\ 8 \to \mathrm{ZMod}\ 2)$
  (`evenBitVectors`, $|\mathcal{S}| = 128$), the fiber-section exchange $\mu_s$ (`muS`), and the
  generalized mixed-gluing involutions $\mu_{t,\mathbf{n}}$ (`muTVec`) and $\mu_{t,n}$ (`muTN`),
  with `muTN_eq_muTVec`, $\mu_{t,\mathbf{n}} \mu_{t,\mathbf{m}} = \mu_{t,\mathbf{n}+\mathbf{m}}$
  (`muTVec_mul`), $[\mu_{t,\mathbf{n}}, \mu_{t,\mathbf{m}}] = 1$ (`muTVec_comm`), and
  $\mu_{t,\mathbf{n}}^2 = 1$ (`muTVec_mul_self`).

## Main declarations

- `Papers.arxiv_2608_21238.evenBitVectors`, `muS`, `muTVec`, `muTN`
- `Papers.arxiv_2608_21238.muTN_eq_muTVec`, `muTVec_mul`, `muTVec_comm`, `muTVec_mul_self`

## Source correspondence

- `G2-SCFT.tex` `\label{eq: mus general definition}`, `\label{eq: mutn general definition}`
  (Section 4.4)
- `G2-SCFT.tex` `\label{eq: more general mutn def}` (Section 5.5),
  `\label{eq: very general mutn def}` (Appendix C)

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_21238

open scoped BigOperators
open TauCeti

/-! ### 1. Even Binary Octets $\mathcal{S}$ and Automorphisms $\mu_s, \mu_{t,\mathbf{n}}$ -/

/-- The subgroup $\mathcal{S} = \{ \mathbf{n} \in (\mathrm{Fin}\ 8 \to \mathrm{ZMod}\ 2) \mid
\sum_{i=1}^8 n_i = 0 \}$ of even-weight binary octets. -/
def evenBitVectors : AddSubgroup (Fin 8 → ZMod 2) :=
  AddMonoidHom.ker
    { toFun := fun v ↦ ∑ i : Fin 8, v i
      map_zero' := by simp
      map_add' := fun u v ↦ by simp [Finset.sum_add_distrib] }

@[simp]
theorem mem_evenBitVectors_iff (v : Fin 8 → ZMod 2) :
    v ∈ evenBitVectors ↔ ∑ i : Fin 8, v i = 0 := by
  rfl

instance instDecidableMemEvenBitVectors (v : Fin 8 → ZMod 2) : Decidable (v ∈ evenBitVectors) :=
  decidable_of_iff (∑ i : Fin 8, v i = 0) (mem_evenBitVectors_iff v).symm

instance instDecidablePredEvenBitVectors : DecidablePred (· ∈ evenBitVectors) :=
  instDecidableMemEvenBitVectors

/-- Equivalence between $\mathcal{S}$ and $\mathrm{Fin}\ 7 \to \mathrm{ZMod}\ 2$ by projecting
onto the first seven bits (the eighth bit equals their sum in $\mathrm{ZMod}\ 2$). -/
private def evenBitVectorsEquivFin7 : evenBitVectors ≃ (Fin 7 → ZMod 2) where
  toFun v i := v.1 i.castSucc
  invFun w := ⟨Fin.snoc w (∑ i : Fin 7, w i), by
    rw [mem_evenBitVectors_iff, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have h2 : ∑ i : Fin 7, w i + ∑ i : Fin 7, w i = (2 : ZMod 2) * ∑ i : Fin 7, w i := by ring
    have hz : (2 : ZMod 2) = 0 := by decide
    rw [h2, hz, zero_mul]⟩
  left_inv v := by
    ext j
    have hv := (mem_evenBitVectors_iff v.1).mp v.2
    rw [Fin.sum_univ_castSucc] at hv
    refine Fin.lastCases ?_ (fun i ↦ by simp) j
    dsimp only
    rw [Fin.snoc_last]
    have hchar : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact hchar _ _ hv
  right_inv w := by
    ext i
    simp

/-- There are $|\mathcal{S}| = 128$ even-weight binary octets. -/
theorem card_evenBitVectors : Fintype.card evenBitVectors = 128 := by
  rw [Fintype.card_congr evenBitVectorsEquivFin7, Fintype.card_pi]
  simp [ZMod.card]

private theorem zmod2_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  revert b; decide

/-- Integer representative $n_i \in \{0, 1\} \subset \mathbb{Z}$ of $b \in \mathrm{ZMod}\ 2$. -/
@[expose]
def bitVal (b : ZMod 2) : ℤ :=
  (b.val : ℤ)

@[simp] theorem bitVal_zero : bitVal 0 = 0 := by decide
@[simp] theorem bitVal_one : bitVal 1 = 1 := by decide
private theorem bitVal_sq (b : ZMod 2) : bitVal b ^ 2 = bitVal b := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide
private theorem bitVal_mul_self (b : ZMod 2) : bitVal b * bitVal b = bitVal b := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

private theorem bitVal_add (a b : ZMod 2) :
    bitVal (a + b) = bitVal a + bitVal b - 2 * bitVal a * bitVal b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

/-- Hamming weight $|\mathbf{n}| = \sum_{i=1}^8 n_i \in \{0, \dots, 8\}$ of a binary octet. -/
@[expose]
def bitWeight (v : Fin 8 → ZMod 2) : ℕ :=
  ∑ i : Fin 8, (v i).val

theorem even_bitWeight_of_mem {v : Fin 8 → ZMod 2} (hv : v ∈ evenBitVectors) :
    Even (bitWeight v) := by
  rw [mem_evenBitVectors_iff] at hv
  have hcast : ((bitWeight v : ℕ) : ZMod 2) = 0 := by
    rw [bitWeight, Nat.cast_sum]
    simpa only [ZMod.natCast_zmod_val] using hv
  rw [Nat.even_iff]
  have hval := congrArg ZMod.val hcast
  simpa [ZMod.val_natCast] using hval

/-- Integer half-weight $\frac{1}{2}|\mathbf{n}| \in \{0, 1, 2, 3, 4\}$ for $\mathbf{n} \in
\mathcal{S}$. -/
@[expose]
def bitHalfWeight (v : evenBitVectors) : ℤ :=
  (bitWeight v.1 : ℤ) / 2

theorem two_mul_bitHalfWeight (v : evenBitVectors) :
    2 * bitHalfWeight v = ∑ i : Fin 8, bitVal (v.1 i) := by
  obtain ⟨k, hk⟩ := even_bitWeight_of_mem v.2
  have hsum : (bitWeight v.1 : ℤ) = ∑ i : Fin 8, bitVal (v.1 i) := by simp [bitWeight, bitVal]
  rw [← hsum]; simp [bitHalfWeight, hk]; omega

theorem bitHalfWeight_add (u v : evenBitVectors) :
    bitHalfWeight (u + v) =
      bitHalfWeight u + bitHalfWeight v - ∑ i : Fin 8, bitVal (u.1 i) * bitVal (v.1 i) := by
  have h2 : 2 * bitHalfWeight (u + v) =
      2 * (bitHalfWeight u + bitHalfWeight v - ∑ i : Fin 8, bitVal (u.1 i) * bitVal (v.1 i)) := by
    rw [two_mul_bitHalfWeight]
    simp only [AddSubgroup.coe_add, Pi.add_apply, bitVal_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have hmul : (∑ x : Fin 8, 2 * bitVal (u.1 x) * bitVal (v.1 x)) =
        2 * ∑ x : Fin 8, bitVal (u.1 x) * bitVal (v.1 x) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul, ← two_mul_bitHalfWeight u, ← two_mul_bitHalfWeight v]; ring
  omega

/-- The prefix binary vector $(1^{2n}, 0^{8-2n}) \in \mathcal{S}$ for $n \in \{0,1,2,3,4\}$. -/
@[expose]
def prefixBitVector (n : Fin 5) : evenBitVectors :=
  ⟨fun i ↦ if i.val < 2 * n.val then 1 else 0, by revert n; decide⟩

@[simp]
theorem bitHalfWeight_prefixBitVector (n : Fin 5) :
    bitHalfWeight (prefixBitVector n) = n.val := by
  revert n; decide

private theorem dp9Coord_eq_of_parts {x y : dp9Lattice}
    (h0 : dp9Coord x 0 = dp9Coord y 0) (h1 : dp9Coord x 1 = dp9Coord y 1)
    (hm : ∀ i : Fin 8, dp9Coord x (Fin.natAdd 2 i) = dp9Coord y (Fin.natAdd 2 i)) : x = y := by
  apply dp9Coord.injective; ext j; fin_cases j
  · exact h0
  · exact h1
  · exact hm 0
  · exact hm 1
  · exact hm 2
  · exact hm 3
  · exact hm 4
  · exact hm 5
  · exact hm 6
  · exact hm 7

theorem dp9Isom_ext {f g : IntegralLattice.Isometry dp9Lattice dp9Lattice}
    (h : ∀ x : dp9Lattice, f.carrierEquiv x = g.carrierEquiv x) : f = g :=
  IntegralLattice.Isometry.carrierEquiv_injective (LinearEquiv.ext h)

theorem dp9Isom_one_carrierEquiv (x : dp9Lattice) :
    (1 : IntegralLattice.Isometry dp9Lattice dp9Lattice).carrierEquiv x = x := by
  rw [IntegralLattice.Isometry.one_def, IntegralLattice.Isometry.carrierEquiv_refl]; rfl

theorem dp9Isom_mul_carrierEquiv (f g : IntegralLattice.Isometry dp9Lattice dp9Lattice)
    (x : dp9Lattice) :
    (f * g).carrierEquiv x = f.carrierEquiv (g.carrierEquiv x) := by
  rw [IntegralLattice.Isometry.mul_def, IntegralLattice.Isometry.carrierEquiv_trans,
    LinearEquiv.trans_apply]

theorem dp9Isom_inv_carrierEquiv (f : IntegralLattice.Isometry dp9Lattice dp9Lattice)
    (x : dp9Lattice) :
    (f⁻¹).carrierEquiv x = f.symm.carrierEquiv x := by
  rw [IntegralLattice.Isometry.inv_def]

attribute [scoped simp]
  dp9Isom_one_carrierEquiv dp9Isom_mul_carrierEquiv dp9Isom_inv_carrierEquiv

private noncomputable def muSLin : dp9Lattice →ₗ[ℤ] dp9Lattice where
  toFun x :=
    dp9Coord x 1 • rulingFiber + dp9Coord x 0 • rulingSection +
      ∑ i : Fin 8, dp9Coord x (Fin.natAdd 2 i) • matterCurve i
  map_add' x y := by
    simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
  map_smul' r x := by
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul]
    rw [smul_add, smul_add, Finset.smul_sum]

private theorem dp9Coord_muSLin (x : dp9Lattice) :
    dp9Coord (muSLin x) 0 = dp9Coord x 1 ∧
      dp9Coord (muSLin x) 1 = dp9Coord x 0 ∧
      ∀ i : Fin 8, dp9Coord (muSLin x) (Fin.natAdd 2 i) = dp9Coord x (Fin.natAdd 2 i) := by
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · simp [muSLin, Fin.sum_univ_eight]
  · simp [muSLin, Fin.sum_univ_eight]
  · fin_cases i <;> simp [muSLin, Fin.sum_univ_eight]

private theorem muSLin_involutive (x : dp9Lattice) : muSLin (muSLin x) = x := by
  obtain ⟨h0, h1, hm⟩ := dp9Coord_muSLin x
  set y := muSLin x
  change dp9Coord y 1 • rulingFiber + dp9Coord y 0 • rulingSection +
    ∑ i : Fin 8, dp9Coord y (Fin.natAdd 2 i) • matterCurve i = x
  rw [h0, h1]; simp only [hm]; exact (eq_ruling_matter_comb x).symm

/-- The S-duality automorphism $\mu_s \in \mathrm{Isometry}(I_{1,9}, I_{1,9})$ exchanging $F$ and
$\Sigma$ while fixing $M_1, \dots, M_8$. -/
noncomputable def muS : IntegralLattice.Isometry dp9Lattice dp9Lattice :=
  IntegralLattice.Isometry.ofCarrierEquiv
    { muSLin with invFun := muSLin, left_inv := muSLin_involutive, right_inv := muSLin_involutive }
    (fun x y ↦ by
      obtain ⟨hx0, hx1, hxm⟩ := dp9Coord_muSLin x
      obtain ⟨hy0, hy1, hym⟩ := dp9Coord_muSLin y
      change dp9Lattice.integralForm (muSLin x) (muSLin y) = dp9Lattice.integralForm x y
      simp only [dp9Lattice_integralForm_apply, hx0, hx1, hxm, hy0, hy1, hym]; ring)

private theorem muS_carrierEquiv_eq (x : dp9Lattice) : muS.carrierEquiv x = muSLin x := by
  simp [muS]

@[simp] theorem muS_carrierEquiv_rulingFiber : muS.carrierEquiv rulingFiber = rulingSection := by
  simp [muS_carrierEquiv_eq, muSLin, Fin.sum_univ_eight]

@[simp] theorem muS_carrierEquiv_rulingSection : muS.carrierEquiv rulingSection = rulingFiber := by
  simp [muS_carrierEquiv_eq, muSLin, Fin.sum_univ_eight]

@[simp] theorem muS_carrierEquiv_matterCurve (i : Fin 8) :
    muS.carrierEquiv (matterCurve i) = matterCurve i := by
  fin_cases i <;> simp [muS_carrierEquiv_eq, muSLin, Fin.sum_univ_eight]

@[simp] theorem muS_carrierEquiv_ellipticFiber :
    muS.carrierEquiv ellipticFiber = ellipticFiber := by
  rw [ellipticFiber_def, map_sub, map_add, map_nsmul, map_nsmul, map_sum]; simp [add_comm]

@[simp] theorem muS_mul_self : muS * muS = 1 := by
  apply dp9Isom_ext; intro x; simp [muS_carrierEquiv_eq, muSLin_involutive]

private noncomputable def muTVecLin (v : evenBitVectors) : dp9Lattice →ₗ[ℤ] dp9Lattice where
  toFun x :=
    (dp9Coord x 0 + bitHalfWeight v * dp9Coord x 1 +
        ∑ i : Fin 8, bitVal (v.1 i) * dp9Coord x (Fin.natAdd 2 i)) • rulingFiber +
      dp9Coord x 1 • rulingSection +
      ∑ i : Fin 8,
        (-bitVal (v.1 i) * dp9Coord x 1 +
          (1 - 2 * bitVal (v.1 i)) * dp9Coord x (Fin.natAdd 2 i)) • matterCurve i
  map_add' x y := by
    simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have h0 :
        dp9Coord x 0 + dp9Coord y 0 + (bitHalfWeight v * dp9Coord x 1 +
            bitHalfWeight v * dp9Coord y 1) +
          (∑ i : Fin 8, bitVal (v.1 i) * dp9Coord x (Fin.natAdd 2 i) +
            ∑ i : Fin 8, bitVal (v.1 i) * dp9Coord y (Fin.natAdd 2 i)) =
        (dp9Coord x 0 + bitHalfWeight v * dp9Coord x 1 +
            ∑ i : Fin 8, bitVal (v.1 i) * dp9Coord x (Fin.natAdd 2 i)) +
          (dp9Coord y 0 + bitHalfWeight v * dp9Coord y 1 +
            ∑ i : Fin 8, bitVal (v.1 i) * dp9Coord y (Fin.natAdd 2 i)) := by ring
    have hm :
        (∑ i : Fin 8,
          (-bitVal (v.1 i) * dp9Coord x 1 + -bitVal (v.1 i) * dp9Coord y 1 +
            ((1 - 2 * bitVal (v.1 i)) * dp9Coord x (Fin.natAdd 2 i) +
              (1 - 2 * bitVal (v.1 i)) * dp9Coord y (Fin.natAdd 2 i))) • matterCurve i) =
        (∑ i : Fin 8,
          (-bitVal (v.1 i) * dp9Coord x 1 +
            (1 - 2 * bitVal (v.1 i)) * dp9Coord x (Fin.natAdd 2 i)) • matterCurve i) +
        (∑ i : Fin 8,
          (-bitVal (v.1 i) * dp9Coord y 1 +
            (1 - 2 * bitVal (v.1 i)) * dp9Coord y (Fin.natAdd 2 i)) • matterCurve i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← add_smul]; congr 1; ring
    rw [h0, add_smul, add_smul, add_smul (dp9Coord x 1) (dp9Coord y 1) rulingSection, hm]
    abel
  map_smul' r x := by
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    have h0 :
        r * dp9Coord x 0 + bitHalfWeight v * (r * dp9Coord x 1) +
          ∑ i : Fin 8, bitVal (v.1 i) * (r * dp9Coord x (Fin.natAdd 2 i)) =
        r * (dp9Coord x 0 + bitHalfWeight v * dp9Coord x 1 +
          ∑ i : Fin 8, bitVal (v.1 i) * dp9Coord x (Fin.natAdd 2 i)) := by
      rw [mul_add, mul_add, Finset.mul_sum]
      congr 1; · ring
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h0, mul_smul, mul_smul, smul_add, smul_add, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_smul]; congr 1; ring

private theorem dp9Coord_muTVecLin (v : evenBitVectors) (x : dp9Lattice) :
    dp9Coord (muTVecLin v x) 0 =
        dp9Coord x 0 + bitHalfWeight v * dp9Coord x 1 +
          ∑ i : Fin 8, bitVal (v.1 i) * dp9Coord x (Fin.natAdd 2 i) ∧
      dp9Coord (muTVecLin v x) 1 = dp9Coord x 1 ∧
      ∀ i : Fin 8,
        dp9Coord (muTVecLin v x) (Fin.natAdd 2 i) =
          -bitVal (v.1 i) * dp9Coord x 1 +
            (1 - 2 * bitVal (v.1 i)) * dp9Coord x (Fin.natAdd 2 i) := by
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · simp [muTVecLin, Fin.sum_univ_eight]
  · simp [muTVecLin, Fin.sum_univ_eight]
  · fin_cases i <;> simp [muTVecLin, Fin.sum_univ_eight]

private theorem muTVecLin_comp (u v : evenBitVectors) (x : dp9Lattice) :
    muTVecLin v (muTVecLin u x) = muTVecLin (u + v) x := by
  obtain ⟨hu0, hu1, hum⟩ := dp9Coord_muTVecLin u x
  obtain ⟨hv0, hv1, hvm⟩ := dp9Coord_muTVecLin v (muTVecLin u x)
  obtain ⟨huv0, huv1, huvm⟩ := dp9Coord_muTVecLin (u + v) x
  refine dp9Coord_eq_of_parts ?_ ?_ (fun i ↦ ?_)
  · rw [hv0, hu0, hu1, huv0, bitHalfWeight_add]
    simp only [hum, AddSubgroup.coe_add, Pi.add_apply, bitVal_add, Fin.sum_univ_eight]; ring
  · rw [hv1, hu1, huv1]
  · rw [hvm i, hu1, hum i, huvm i]
    simp only [AddSubgroup.coe_add, Pi.add_apply, bitVal_add]; ring

private theorem muTVecLin_zero (x : dp9Lattice) : muTVecLin 0 x = x := by
  have hz : bitHalfWeight 0 = 0 := by decide
  rw [muTVecLin, LinearMap.coe_mk, AddHom.coe_mk, hz]
  simp only [AddSubgroup.coe_zero, Pi.zero_apply, bitVal_zero, zero_mul, add_zero,
    Finset.sum_const_zero, mul_zero, sub_zero, one_mul, neg_zero, zero_add]
  exact (eq_ruling_matter_comb x).symm

private theorem muTVecLin_involutive (v : evenBitVectors) (x : dp9Lattice) :
    muTVecLin v (muTVecLin v x) = x := by
  rw [muTVecLin_comp]
  have hv2 : v + v = 0 := by
    ext i; change v.1 i + v.1 i = 0; generalize v.1 i = a; fin_cases a <;> decide
  rw [hv2, muTVecLin_zero]

/-- Generalized mixed-gluing involution $\mu_{t,\mathbf{n}} \in \mathrm{Isometry}(I_{1,9}, I_{1,9})$
for $\mathbf{n} \in \mathcal{S}$. -/
noncomputable def muTVec (v : evenBitVectors) : IntegralLattice.Isometry dp9Lattice dp9Lattice :=
  IntegralLattice.Isometry.ofCarrierEquiv
    { muTVecLin v with
      invFun := muTVecLin v
      left_inv := muTVecLin_involutive v
      right_inv := muTVecLin_involutive v }
    (fun x y ↦ by
      obtain ⟨hx0, hx1, hxm⟩ := dp9Coord_muTVecLin v x
      obtain ⟨hy0, hy1, hym⟩ := dp9Coord_muTVecLin v y
      change dp9Lattice.integralForm (muTVecLin v x) (muTVecLin v y) = dp9Lattice.integralForm x y
      simp only [dp9Lattice_integralForm_apply, hx0, hx1, hxm, hy0, hy1, hym]
      have hterm : ∀ i : Fin 8,
          (-bitVal (v.1 i) * dp9Coord x 1 +
              (1 - 2 * bitVal (v.1 i)) * dp9Coord x (Fin.natAdd 2 i)) *
            (-bitVal (v.1 i) * dp9Coord y 1 +
              (1 - 2 * bitVal (v.1 i)) * dp9Coord y (Fin.natAdd 2 i)) =
          bitVal (v.1 i) * (dp9Coord x 1 * dp9Coord y 1) +
            bitVal (v.1 i) * (dp9Coord x 1 * dp9Coord y (Fin.natAdd 2 i) +
              dp9Coord y 1 * dp9Coord x (Fin.natAdd 2 i)) +
            dp9Coord x (Fin.natAdd 2 i) * dp9Coord y (Fin.natAdd 2 i) := fun i ↦ by
        have hb := bitVal_mul_self (v.1 i)
        linear_combination
          (dp9Coord x 1 * dp9Coord y 1 +
            2 * (dp9Coord x 1 * dp9Coord y (Fin.natAdd 2 i) +
              dp9Coord y 1 * dp9Coord x (Fin.natAdd 2 i)) +
            4 * dp9Coord x (Fin.natAdd 2 i) * dp9Coord y (Fin.natAdd 2 i)) * hb
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← two_mul_bitHalfWeight v,
        Fin.sum_univ_eight]
      ring)

private theorem muTVec_carrierEquiv_eq (v : evenBitVectors) (x : dp9Lattice) :
    (muTVec v).carrierEquiv x = muTVecLin v x := by simp [muTVec]

/-- The mixed-gluing involution $\mu_{t,n} = \mu_{t,(1^{2n}, 0^{8-2n})}$ for
$n \in \{0,\dots,4\}$. -/
noncomputable def muTN (n : Fin 5) : IntegralLattice.Isometry dp9Lattice dp9Lattice :=
  muTVec (prefixBitVector n)

theorem muTN_eq_muTVec (n : Fin 5) : muTN n = muTVec (prefixBitVector n) := by rw [muTN]

@[simp]
theorem muTVec_carrierEquiv_rulingFiber (v : evenBitVectors) :
    (muTVec v).carrierEquiv rulingFiber = rulingFiber := by
  simp [muTVec_carrierEquiv_eq, muTVecLin, Fin.sum_univ_eight]

@[simp]
theorem muTVec_carrierEquiv_rulingSection (v : evenBitVectors) :
    (muTVec v).carrierEquiv rulingSection =
      rulingSection + bitHalfWeight v • rulingFiber -
        ∑ i : Fin 8, bitVal (v.1 i) • matterCurve i := by
  have hp : ∀ i : Fin 8, (Pi.single 1 1 : Fin 10 → ℤ) (Fin.natAdd 2 i) = 0 := by decide
  rw [muTVec_carrierEquiv_eq, muTVecLin, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [dp9Coord_rulingSection, hp, mul_zero, Finset.sum_const_zero, add_zero,
    Pi.single_eq_of_ne (by decide : (0 : Fin 10) ≠ 1), Pi.single_eq_same, mul_one, zero_add,
    one_smul, neg_smul, Finset.sum_neg_distrib]
  abel

@[simp]
theorem muTVec_carrierEquiv_matterCurve (v : evenBitVectors) (i : Fin 8) :
    (muTVec v).carrierEquiv (matterCurve i) =
      if v.1 i = 1 then rulingFiber - matterCurve i else matterCurve i := by
  rw [muTVec_carrierEquiv_eq]
  have hn0 : ∀ m : Fin 8, Fin.natAdd 2 m ≠ 0 := by decide
  have hn1 : ∀ m : Fin 8, Fin.natAdd 2 m ≠ 1 := by decide
  have hinj : ∀ k : Fin 8, (Fin.natAdd 2 k = Fin.natAdd 2 i) ↔ k = i := by revert i; decide
  have hmc0 : dp9Coord (matterCurve i) 0 = 0 := by simp [(hn0 i).symm]
  have hmc1 : dp9Coord (matterCurve i) 1 = 0 := by simp [(hn1 i).symm]
  have hmck : ∀ k : Fin 8, dp9Coord (matterCurve i) (Fin.natAdd 2 k) = if k = i then 1 else 0 :=
    fun k ↦ by simp [Pi.single_apply, hinj k]
  obtain ⟨h0, h1, hm⟩ := dp9Coord_muTVecLin v (matterCurve i)
  rcases zmod2_eq_zero_or_one (v.1 i) with hv | hv
  · have hbv : bitVal (v.1 i) = 0 := by rw [hv]; decide
    have hite : (if v.1 i = 1 then rulingFiber - matterCurve i else matterCurve i) =
        matterCurve i := by simp [hv]
    rw [hite]
    refine dp9Coord_eq_of_parts ?_ (by rw [h1]) (fun k ↦ ?_)
    · rw [h0, hmc0, hmc1]; simp [hmck, hbv]
    · rw [hm k, hmc1, hmck k]; by_cases hki : k = i <;> simp [hki, hbv]
  · have hbv : bitVal (v.1 i) = 1 := by rw [hv]; decide
    have hite : (if v.1 i = 1 then rulingFiber - matterCurve i else matterCurve i) =
        rulingFiber - matterCurve i := by simp [hv]
    rw [hite]
    refine dp9Coord_eq_of_parts ?_ ?_ (fun k ↦ ?_)
    · rw [h0, hmc0, hmc1]; simp [hmck, hbv, (hn0 i).symm]
    · rw [h1, hmc1]; simp [(hn1 i).symm]
    · rw [hm k, hmc1, hmck k]
      simp only [map_sub, Pi.sub_apply, dp9Coord_rulingFiber, Pi.single_eq_of_ne (hn0 k), hmck k]
      by_cases hki : k = i <;> simp [hki, hbv]

@[simp]
theorem muTVec_carrierEquiv_ellipticFiber (v : evenBitVectors) :
    (muTVec v).carrierEquiv ellipticFiber = ellipticFiber := by
  rw [ellipticFiber_def, map_sub, map_add, map_nsmul, map_nsmul, map_sum]
  simp only [muTVec_carrierEquiv_rulingFiber, muTVec_carrierEquiv_rulingSection]
  have hm :
      (∑ x : Fin 8, (muTVec v).carrierEquiv (matterCurve x)) =
        (∑ x : Fin 8, bitVal (v.1 x) • rulingFiber) +
          ∑ x : Fin 8, (1 - 2 * bitVal (v.1 x)) • matterCurve x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [muTVec_carrierEquiv_matterCurve]
    rcases zmod2_eq_zero_or_one (v.1 i) with hv | hv
    · simp [hv]
    · simp only [hv, ↓reduceIte, bitVal_one, one_smul]; norm_num; abel
  rw [hm, ← Finset.sum_smul, ← two_mul_bitHalfWeight v, two_nsmul, two_nsmul]
  have hsum :
      (∑ i : Fin 8, bitVal (v.1 i) • matterCurve i) +
          (∑ i : Fin 8, bitVal (v.1 i) • matterCurve i) +
          ∑ x : Fin 8, (1 - 2 * bitVal (v.1 x)) • matterCurve x =
        ∑ x : Fin 8, matterCurve x := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_smul, ← add_smul]
    have h1 : bitVal (v.1 i) + bitVal (v.1 i) + (1 - 2 * bitVal (v.1 i)) = 1 := by ring
    rw [h1, one_smul]
  have hhalf : (2 * bitHalfWeight v) • rulingFiber =
      bitHalfWeight v • rulingFiber + bitHalfWeight v • rulingFiber := by
    rw [mul_smul, two_zsmul]
  rw [hhalf, ← hsum]; abel

/-- Group homomorphism law $\mu_{t,\mathbf{n}} \mu_{t,\mathbf{m}} = \mu_{t,\mathbf{n}+\mathbf{m}}$.
-/
@[simp]
theorem muTVec_mul (u v : evenBitVectors) : muTVec u * muTVec v = muTVec (u + v) := by
  apply dp9Isom_ext; intro x
  simp only [dp9Isom_mul_carrierEquiv, muTVec_carrierEquiv_eq]
  rw [muTVecLin_comp, add_comm]

/-- Commutativity $[\mu_{t,\mathbf{n}}, \mu_{t,\mathbf{m}}] = 1$ of mixed-gluing involutions. -/
theorem muTVec_comm (u v : evenBitVectors) : muTVec u * muTVec v = muTVec v * muTVec u := by
  rw [muTVec_mul, muTVec_mul, add_comm]

@[simp]
theorem muTVec_zero : muTVec 0 = 1 := by
  apply dp9Isom_ext; intro x; simp [muTVec_carrierEquiv_eq, muTVecLin_zero]

/-- Involutivity $\mu_{t,\mathbf{n}}^2 = 1$ of every mixed-gluing automorphism. -/
theorem muTVec_mul_self (v : evenBitVectors) : muTVec v * muTVec v = 1 := by
  have hv2 : v + v = 0 := by
    ext i; change v.1 i + v.1 i = 0; generalize v.1 i = a; fin_cases a <;> decide
  rw [muTVec_mul, hv2, muTVec_zero]

@[simp]
theorem muTN_mul_self (n : Fin 5) : muTN n * muTN n = 1 :=
  muTVec_mul_self (prefixBitVector n)

end Papers.arxiv_2608_21238
