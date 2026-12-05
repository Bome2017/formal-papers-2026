module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanmin Guo and Ruihu Li, "Construction of EAQECCs with imperfect ebits", arXiv:2605.23119 (v1,
2026-05-22), https://arxiv.org/abs/2605.23119. Original paper copyright (c) 2026 Guanmin Guo and
Ruihu Li, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2605_23119.StabilizerCodes

import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Ring

/-!
# Section 2.3 Normalizer, Scalar-Coset, and Entanglement-Subgroup Counterexamples

Formal counterexamples on canonical Pauli-group carriers documenting normalizer, scalar-coset,
and entanglement-subgroup cardinality phenomena in Section 2.3 (lines 320–337) of Guanmin Guo and
Ruihu Li, *Construction of EAQECCs with imperfect ebits* (`arXiv:2605.23119v1`).

## Main results

- `Papers.arxiv_2605_23119.erratum_2c_normalizer_eq_top`: whenever `𝒮` contains the scalar
  center, `Subgroup.normalizer (𝒮 : Set _) = ⊤` and `𝒮 ⊓ Subgroup.normalizer (𝒮 : Set _) = 𝒮`.
- `Papers.arxiv_2605_23119.erratum_2c_entanglement_subgroup_card_gt`: any subgroup `𝒮_E`
  containing two non-commuting Pauli elements satisfies
  `p * Nat.card (pauliTau hαβ '' 𝒮_E) ≤ Nat.card 𝒮_E` and
  `Nat.card (pauliTau hαβ '' 𝒮_E) < Nat.card 𝒮_E`.
- `Papers.arxiv_2605_23119.erratum_2c_center_in_centralizer_diff`: for scalar-free `𝒮`,
  `pauliCentralizer 𝒮 \ 𝒮` contains a non-identity weight-`0` scalar element.

## Source notes

- Section 2.3 (lines 320–337, normalizer `𝒩(𝒮)`, scalar cosets in `𝒩(𝒮) \ 𝒮`, and `|𝒮_E|`):
  (1) the group-theoretic normalizer `Subgroup.normalizer (𝒮 : Set _)` equals `⊤` whenever `𝒮`
  contains the scalar center, so `𝒮 ⊓ Subgroup.normalizer (𝒮 : Set _) = 𝒮` is non-isotropic for
  `c ≥ 1` (`erratum_2c_normalizer_eq_top`); (2) for `c ≥ 1`, any subgroup `𝒮_E ≤ ℰ_n` lifting a
  `2c`-dimensional symplectic subspace contains nontrivial commutators and has
  `|𝒮_E| ≥ p · q^{2c} > q^{2c}` (`erratum_2c_entanglement_subgroup_card_gt`); and (3) when `𝒮` is
  scalar-free (`Disjoint 𝒮 Z`), non-identity scalars in `Z \ {1}` lie in
  `pauliCentralizer 𝒮 \ 𝒮` with weight `0` (`erratum_2c_center_in_centralizer_diff`), so logical
  distances quotient out scalars (`pauliTau U ∉ pauliTau '' 𝒮`).

## References

- Guanmin Guo and Ruihu Li, *Construction of EAQECCs with imperfect ebits*, `arXiv:2605.23119v1`
  (2026), Section 2.3 (lines 320–337).
-/

public section

namespace Papers.arxiv_2605_23119

section StabilizerNotes

variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] {α β : Module.Basis I (ZMod p) F}

/-- **Erratum 2(c)(i) counterexample**: whenever a Pauli subgroup `𝒮 ≤ Matrix.quditPauliGroup α β J`
contains the scalar center, its group-theoretic normalizer `Subgroup.normalizer (𝒮 : Set _)` is `⊤`,
so `𝒮 ⊓ Subgroup.normalizer (𝒮 : Set _) = 𝒮` (which fails to be isotropic whenever `𝒮` is
non-Abelian). -/
theorem erratum_2c_normalizer_eq_top {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    (hcent : Subgroup.center (Matrix.quditPauliGroup α β J) ≤ 𝒮) :
    Subgroup.normalizer (𝒮 : Set (Matrix.quditPauliGroup α β J)) = ⊤ ∧
      𝒮 ⊓ Subgroup.normalizer (𝒮 : Set (Matrix.quditPauliGroup α β J)) = 𝒮 := by
  have hnorm : Subgroup.normalizer (𝒮 : Set (Matrix.quditPauliGroup α β J)) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    rw [Subgroup.mem_normalizer_iff]
    intro h
    have hcomm_tau : pauliTau hαβ (g * h * g⁻¹) = pauliTau hαβ h := by
      rw [pauliTau_mul, pauliTau_mul, pauliTau_inv, add_comm, ← add_assoc, neg_add_cancel,
        zero_add]
    refine ⟨fun hh ↦ ?_, fun hh ↦ ?_⟩
    · have h0 : pauliTau hαβ ((g * h * g⁻¹) * h⁻¹) = 0 := by
        rw [pauliTau_mul, pauliTau_inv, hcomm_tau, add_neg_cancel]
      have hz := hcent ((pauliTau_eq_zero_iff_mem_center hαβ _).mp h0)
      rw [← inv_mul_cancel_right (g * h * g⁻¹) h]
      exact 𝒮.mul_mem hz hh
    · have h0 : pauliTau hαβ (h * (g * h * g⁻¹)⁻¹) = 0 := by
        rw [pauliTau_mul, pauliTau_inv, hcomm_tau, add_neg_cancel]
      have hz := hcent ((pauliTau_eq_zero_iff_mem_center hαβ _).mp h0)
      rw [← inv_mul_cancel_right h (g * h * g⁻¹)]
      exact 𝒮.mul_mem hz hh
  exact ⟨hnorm, by rw [hnorm, inf_top_eq]⟩

/-- **Erratum 2(c)(ii) counterexample**: for any subgroup `𝒮_E ≤ Matrix.quditPauliGroup α β J`
containing two non-commuting elements (`c ≥ 1`), the commutator subgroup generates a cyclic
central subgroup of order at least `p`, so `Nat.card 𝒮_E ≥ p * Nat.card (pauliTau hαβ '' 𝒮_E) >
Nat.card (pauliTau hαβ '' 𝒮_E)`. -/
theorem erratum_2c_entanglement_subgroup_card_gt {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮_E : Subgroup (Matrix.quditPauliGroup α β J))
    (U V : Matrix.quditPauliGroup α β J) (hU : U ∈ 𝒮_E) (hV : V ∈ 𝒮_E)
    (hnc : traceSymplecticInner p (pauliTau hαβ U) (pauliTau hαβ V) ≠ 0) :
    p * Nat.card (pauliTau hαβ '' (𝒮_E : Set (Matrix.quditPauliGroup α β J))) ≤ Nat.card 𝒮_E ∧
    Nat.card (pauliTau hαβ '' (𝒮_E : Set (Matrix.quditPauliGroup α β J))) < Nat.card 𝒮_E := by
  classical
  have : Finite (Matrix.quditPauliGroup α β J) := finite_quditPauliGroup hαβ
  let _ := Fintype.ofFinite (Matrix.quditPauliGroup α β J)
  let _ := Fintype.ofFinite 𝒮_E
  let _ := Fintype.ofFinite (pauliTau hαβ '' (𝒮_E : Set (Matrix.quditPauliGroup α β J)))
  let W : Matrix.quditPauliGroup α β J := U * V * U⁻¹ * V⁻¹
  have hW_mem : W ∈ 𝒮_E :=
    𝒮_E.mul_mem (𝒮_E.mul_mem (𝒮_E.mul_mem hU hV) (𝒮_E.inv_mem hU)) (𝒮_E.inv_mem hV)
  obtain ⟨r₁, hr₁⟩ := pauliTau_spec hαβ U
  obtain ⟨r₂, hr₂⟩ := pauliTau_spec hαβ V
  let θ : ZMod p := -traceSymplecticInner p (pauliTau hαβ U) (pauliTau hαβ V)
  have hθ_ne : θ ≠ 0 := neg_ne_zero.mpr hnc
  have hcomm_mat : U.1.1 * V.1.1 = WeylHeisenberg.rootOfUnity θ • (V.1.1 * U.1.1) := by
    rw [hr₁, hr₂, smul_mul_smul_comm, smul_mul_smul_comm, Matrix.quditPauli_mul_comm hαβ,
      quditSymplecticTrace_sub_eq_neg_traceSymplecticInner, smul_smul, smul_smul]
    congr 1; dsimp only [θ]; ring
  have hW_mat : W.1.1 = WeylHeisenberg.rootOfUnity θ • (1 : Matrix (J → I → ZMod p) _ ℂ) := by
    have hinv_eq : (U⁻¹ * V⁻¹).1.1 = ((V * U)⁻¹).1.1 := by rw [mul_inv_rev]
    calc
      W.1.1 = (U.1.1 * V.1.1) * (U⁻¹ * V⁻¹).1.1 := by simp only [W, mul_assoc]; rfl
      _ = (WeylHeisenberg.rootOfUnity θ • (V * U).1.1) * ((V * U)⁻¹).1.1 := by
        rw [hcomm_mat, hinv_eq]; rfl
      _ = WeylHeisenberg.rootOfUnity θ • ((V * U) * (V * U)⁻¹).1.1 := by
        rw [smul_mul_assoc]; rfl
      _ = WeylHeisenberg.rootOfUnity θ • 1 := by rw [mul_inv_cancel]; rfl
  have hW_pow : ∀ m : ℕ, (W ^ m).1.1 =
      WeylHeisenberg.rootOfUnity (m • θ) • (1 : Matrix (J → I → ZMod p) _ ℂ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hmul : (W ^ (m + 1)).1.1 = (W ^ m).1.1 * W.1.1 := by rw [pow_succ]; rfl
      rw [hmul, ih, hW_mat, smul_mul_smul_comm, mul_one, ← WeylHeisenberg.rootOfUnity_add,
        succ_nsmul, add_comm]
  let tauHom : 𝒮_E →* Multiplicative (SymplecticSpace F J) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (pauliTau hαβ g.1)
      map_one' := by simp [pauliTau_one]
      map_mul' := fun g₁ g₂ ↦ by simp [pauliTau_mul, ofAdd_add] }
  let K : Subgroup 𝒮_E := tauHom.ker
  have hW_ker : (⟨W, hW_mem⟩ : 𝒮_E) ∈ K := by
    rw [MonoidHom.mem_ker]
    change Multiplicative.ofAdd (pauliTau hαβ W) = 1
    rw [← ofAdd_zero]
    congr 1
    rw [pauliTau_eq_zero_iff_mem_center hαβ, Matrix.mem_center_quditPauliGroup_iff hαβ]
    refine ⟨((2 * θ.val : ℕ) : ZMod (2 * p)), ?_⟩
    have : NeZero (2 * p) := ⟨mul_ne_zero (by omega) (Fact.out : p.Prime).ne_zero⟩
    have hlt : 2 * θ.val < 2 * p := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt θ) (by omega)
    rw [hW_mat, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, pow_mul, Matrix.quditHalfPhase_sq,
      WeylHeisenberg.rootOfUnity_pow, mul_one, ZMod.natCast_zmod_val]
  have hinj_pow : Function.Injective (fun a : ZMod p ↦ (⟨W, hW_mem⟩ : 𝒮_E) ^ a.val) := by
    intro a b hab
    have hmat_eq : (W ^ a.val).1.1 = (W ^ b.val).1.1 := by
      have h1 := congrArg (fun g : 𝒮_E ↦ g.1.1.1) hab
      simpa using h1
    rw [hW_pow a.val, hW_pow b.val] at hmat_eq
    have h00 := congr_fun₂ hmat_eq (0 : J → I → ZMod p) (0 : J → I → ZMod p)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    have hroot : WeylHeisenberg.rootOfUnity (a.val • θ - b.val • θ) = 1 := by
      rw [sub_eq_add_neg, WeylHeisenberg.rootOfUnity_add, h00, WeylHeisenberg.rootOfUnity_neg,
        mul_inv_cancel₀ (by rw [WeylHeisenberg.rootOfUnity_def]; exact Complex.exp_ne_zero _)]
    have hsub0 : a.val • θ - b.val • θ = 0 := (WeylHeisenberg.rootOfUnity_eq_one_iff _).mp hroot
    rw [nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ← sub_mul] at hsub0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub0).resolve_right hθ_ne)
  have hp_le_ker : p ≤ Nat.card K := by
    have hinj' : Function.Injective (fun a : ZMod p ↦
        (⟨(⟨W, hW_mem⟩ : 𝒮_E) ^ a.val, K.pow_mem hW_ker a.val⟩ : K)) :=
      fun a b h ↦ hinj_pow (congrArg Subtype.val h)
    have hle := Fintype.card_le_of_injective _ hinj'
    rwa [ZMod.card p, ← Nat.card_eq_fintype_card] at hle
  have hrange_bij : Function.Bijective
      (fun x : pauliTau hαβ '' (𝒮_E : Set (Matrix.quditPauliGroup α β J)) ↦
        (⟨Multiplicative.ofAdd x.1, by
          obtain ⟨g, hg, hgx⟩ := x.2
          exact ⟨⟨g, hg⟩, by simp [tauHom, hgx]⟩⟩ : tauHom.range)) := by
    refine ⟨fun x y hxy ↦ ?_,
      fun ⟨y, ⟨g, hg⟩, hy⟩ ↦ ⟨⟨pauliTau hαβ g, g, hg, rfl⟩, Subtype.ext hy⟩⟩
    exact Subtype.ext (Multiplicative.ofAdd.injective (congrArg (fun z : tauHom.range ↦ z.1) hxy))
  have hcard_range : Nat.card tauHom.range =
      Nat.card (pauliTau hαβ '' (𝒮_E : Set (Matrix.quditPauliGroup α β J))) :=
    (Nat.card_congr (Equiv.ofBijective _ hrange_bij)).symm
  have hlagrange : Nat.card 𝒮_E = Nat.card tauHom.range * Nat.card K := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup K,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange tauHom).toEquiv]
  have himg_pos : 0 < Nat.card (pauliTau hαβ '' (𝒮_E : Set (Matrix.quditPauliGroup α β J))) := by
    have : Nonempty (pauliTau hαβ '' (𝒮_E : Set (Matrix.quditPauliGroup α β J))) :=
      ⟨⟨pauliTau hαβ U, ⟨U, hU, rfl⟩⟩⟩
    exact Nat.card_pos
  have hle : p * Nat.card (pauliTau hαβ '' (𝒮_E : Set (Matrix.quditPauliGroup α β J))) ≤
      Nat.card 𝒮_E := by
    rw [hlagrange, hcard_range, mul_comm]
    exact Nat.mul_le_mul_left _ hp_le_ker
  refine ⟨hle, lt_of_lt_of_le ?_ hle⟩
  simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (Fact.out : p.Prime).one_lt himg_pos

/-- **Erratum 2(c)(iii) counterexample**: whenever a stabilizer `𝒮` is scalar-free
(`Disjoint 𝒮 Z`), there exists a weight-`0` scalar element `U ∈ pauliCentralizer 𝒮` with `U ∉ 𝒮`,
so `min {wt(g) : g ∈ C(𝒮) \ 𝒮} = 0` unless scalars are factored out via `pauliTau`. -/
theorem erratum_2c_center_in_centralizer_diff {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    (hfree : Disjoint 𝒮 (Subgroup.center (Matrix.quditPauliGroup α β J))) :
    ∃ U ∈ pauliCentralizer 𝒮, U ∉ 𝒮 ∧ pauliWeight hαβ U = 0 := by
  let U : Matrix.quditPauliGroup α β J :=
    ⟨⟨Matrix.quditHalfPhase p • 1, Matrix.quditHalfPhase_smul_one_mem_unitaryGroup p⟩,
      Matrix.quditHalfPhase_one_mem_quditPauliGroup α β J⟩
  have hU_tau : pauliTau hαβ U = 0 := by
    refine pauliTau_eq_of_eq_smul hαβ (r := 1) (a := 0) (b := 0) ?_
    have : NeZero (2 * p) := ⟨mul_ne_zero (by omega) (Fact.out : p.Prime).ne_zero⟩
    have hlt : 1 < 2 * p := by have := (Fact.out : p.Prime).two_le; omega
    have h1 : (1 : ZMod (2 * p)).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast_of_lt hlt]
    simp [U, h1]
  have hU_cent_Z : U ∈ Subgroup.center (Matrix.quditPauliGroup α β J) :=
    (pauliTau_eq_zero_iff_mem_center hαβ U).mp hU_tau
  have hU_cent : U ∈ pauliCentralizer 𝒮 := by
    rw [pauliCentralizer_def]
    exact Subgroup.center_le_centralizer (𝒮 : Set (Matrix.quditPauliGroup α β J)) hU_cent_Z
  have hU_ne1 : U ≠ 1 := by
    intro h1
    have hmat : Matrix.quditHalfPhase p • (1 : Matrix (J → I → ZMod p) _ ℂ) = 1 :=
      congrArg (fun g : Matrix.quditPauliGroup α β J ↦ g.1.1) h1
    have h00 := congr_fun₂ hmat 0 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    have hsq : Matrix.quditHalfPhase p ^ 2 = 1 := by rw [sq, h00, mul_one]
    rw [Matrix.quditHalfPhase_sq, WeylHeisenberg.rootOfUnity_eq_one_iff] at hsq
    exact one_ne_zero hsq
  have hU_not : U ∉ 𝒮 := fun hU ↦ hU_ne1 (Subgroup.disjoint_def.mp hfree hU hU_cent_Z)
  exact ⟨U, hU_cent, hU_not, (pauliWeight_eq_zero_iff hαβ U).mpr hU_cent_Z⟩

end StabilizerNotes

end Papers.arxiv_2605_23119
