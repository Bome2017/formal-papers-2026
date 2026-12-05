module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "Universality results for
   random matrices over finite local rings", arXiv:2601.10821 (v2),
   https://arxiv.org/abs/2601.10821. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10821.SawinWood
public import PaperLib.NumberTheory.NumberField.CohenLenstra.Basic
public import PaperLib.NumberTheory.NumberField.CohenLenstra.PadicHaarMeasure
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.ZMod.LocalRing

import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.Data.ZMod.Torsion

/-!
# Friedman--Washington Specializations over $\mathbb{Z}/p^e$ and $\mathbb{Z}_p$

This module derives the Friedman--Washington rectangular and square Haar cokernel laws over
$\mathbb{Z}/p^e$ and $\mathbb{Z}_p$ from the Sawin--Wood formula.

## Main declarations

* `minPresDiff_zmod_pow_eq_zero`, `sawinWoodWeight_zmod_pow_zero`,
  `sawinWoodWeight_zmod_pow_nonneg`, `padicMatrixHaarProb`, `padicMatrixHaarProb_square_eq`,
  `tendsto_padicMatrix_coker_prob`, `tendsto_padicMatrix_coker_prob_zero`.

## Source correspondence

Corresponds to `Main_File.tex` (§1.1, lines 105–139, 162).

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix

universe u v w

namespace Papers.arxiv_2601_10821

/-! ### 6. Friedman--Washington specializations over `ZMod (p ^ e)` and `ℤ_[p]` -/


section ZModPow

private lemma ker_castHom_pow (p e : ℕ) [Fact p.Prime] [NeZero e] :
    IsLocalRing.maximalIdeal (ZMod (p ^ e)) =
      RingHom.ker (ZMod.castHom (dvd_pow_self p (NeZero.ne e)) (ZMod p)) := by
  let _ : Field (ZMod p) := ZMod.instField p
  have _ := ZMod.isLocalHom_castHom_pow (n := p) (NeZero.ne e)
  have hm := IsLocalRing.maximalIdeal_comap (ZMod.castHom (dvd_pow_self p (NeZero.ne e)) (ZMod p))
  rw [IsLocalRing.maximalIdeal_eq_bot] at hm
  rw [← hm]
  ext x
  simp [Ideal.mem_comap]

private lemma maximalIdeal_zmod_pow_smul_eq (p e : ℕ) [Fact p.Prime] [NeZero e]
    (A : Type v) [AddCommGroup A] [Module (ZMod (p ^ e)) A] :
    (IsLocalRing.maximalIdeal (ZMod (p ^ e)) • (⊤ : Submodule (ZMod (p ^ e)) A)).toAddSubgroup =
      AddCommGroup.nsmulSubgroup A p := by
  ext a
  rw [Submodule.mem_toAddSubgroup, AddCommGroup.mem_nsmulSubgroup_iff]
  constructor
  · intro ha
    refine Submodule.smul_induction_on ha ?_ ?_
    · intro r hr b _
      rw [ker_castHom_pow, RingHom.mem_ker, ZMod.castHom_apply] at hr
      obtain ⟨k, hk⟩ := ZMod.natCast_zmod_surjective r
      have hp_dvd : p ∣ k := by
        rw [← ZMod.natCast_eq_zero_iff]
        have : ((k : ZMod (p ^ e)).cast : ZMod p) = (k : ZMod p) :=
          ZMod.cast_natCast (dvd_pow_self p (NeZero.ne e)) k
        rw [← hk, this] at hr
        exact hr
      obtain ⟨q, rfl⟩ := hp_dvd
      refine ⟨q • b, ?_⟩
      rw [← hk, Nat.cast_smul_eq_nsmul, mul_nsmul, nsmul_left_comm]
    · rintro x y ⟨ax, rfl⟩ ⟨ay, rfl⟩
      exact ⟨ax + ay, by simp [smul_add]⟩
  · rintro ⟨b, rfl⟩
    have hp_mem : (p : ZMod (p ^ e)) ∈ IsLocalRing.maximalIdeal (ZMod (p ^ e)) := by
      rw [ker_castHom_pow, RingHom.mem_ker, ZMod.castHom_apply,
        ZMod.cast_natCast (dvd_pow_self p (NeZero.ne e)), ZMod.natCast_self]
    rw [← Nat.cast_smul_eq_nsmul (ZMod (p ^ e))]
    exact Submodule.smul_mem_smul hp_mem Submodule.mem_top

private lemma minGenCount_zmod_pow_eq (p e : ℕ) [Fact p.Prime] [NeZero e]
    (A : Type v) [AddCommGroup A] [Module (ZMod (p ^ e)) A] [Finite A] :
    minGenCount (ZMod (p ^ e)) A = AddCommGroup.pRank A p := by
  classical
  have hp : p.Prime := Fact.out
  let R := ZMod (p ^ e)
  let _ : Field (R ⧸ IsLocalRing.maximalIdeal R) := Ideal.Quotient.field _
  let k := R ⧸ IsLocalRing.maximalIdeal R
  let _ : Field (ZMod p) := ZMod.instField p
  let _ := Fintype.ofFinite A
  have hr_surj : Function.Surjective (ZMod.castHom (dvd_pow_self p (NeZero.ne e)) (ZMod p)) :=
    ZMod.ringHom_surjective _
  let e_k : k ≃+* ZMod p :=
    (Ideal.quotEquivOfEq (ker_castHom_pow p e)).trans
      (RingHom.quotientKerEquivOfSurjective hr_surj)
  have hcard_quot :
      Nat.card (A ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R A))) =
        p ^ AddCommGroup.pRank A p := by
    have hmk : Nat.card (A ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R A))) =
        Nat.card (A ⧸ AddCommGroup.nsmulSubgroup A p) := by
      refine Nat.card_congr (QuotientAddGroup.congr _ _ (AddEquiv.refl A) ?_).toEquiv
      simpa using maximalIdeal_zmod_pow_smul_eq p e A
    rw [hmk]
    have hsplit : Nat.card (A ⧸ AddCommGroup.nsmulSubgroup A p) *
        Nat.card (AddCommGroup.nsmulSubgroup A p) = Nat.card A := by
      have hsub := AddSubgroup.card_mul_index (AddCommGroup.nsmulSubgroup A p)
      rw [AddSubgroup.index_eq_card, mul_comm] at hsub
      exact hsub
    have hns := AddCommGroup.card_nsmulSubgroup_mul_card_torsionBy A p
    have hpos : 0 < Nat.card (AddCommGroup.nsmulSubgroup A p) := Nat.card_pos
    have hcard_eq : Nat.card (A ⧸ AddCommGroup.nsmulSubgroup A p) =
        Nat.card (AddSubgroup.torsionBy A (p : ℤ)) := by
      have hmul : Nat.card (A ⧸ AddCommGroup.nsmulSubgroup A p) *
          Nat.card (AddCommGroup.nsmulSubgroup A p) =
          Nat.card (AddSubgroup.torsionBy A (p : ℤ)) *
          Nat.card (AddCommGroup.nsmulSubgroup A p) := by
        rw [hsplit, ← hns, mul_comm]
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
    rw [hcard_eq, AddCommGroup.card_torsionBy_prime_eq_pow_pRank hp]
  have hfin_k : Nat.card k = p := by
    rw [Nat.card_congr e_k.toEquiv, Nat.card_zmod]
  have hfin_V :
      Nat.card (A ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R A))) =
        Nat.card k ^ minGenCount R A := by
    let V := A ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R A))
    let b := Module.finBasis k V
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_fin]
    rfl
  rw [hfin_V, hfin_k] at hcard_quot
  exact Nat.pow_right_injective hp.two_le hcard_quot

/-- For a prime `p`, `e ≠ 0`, and any finite `ZMod (p ^ e)`-module `A` annihilated by
`p ^ (e - 1)`, the minimal presentation invariant satisfies `minPresDiff (ZMod (p ^ e)) A = 0`. -/
theorem minPresDiff_zmod_pow_eq_zero (p e : ℕ) [Fact p.Prime] [NeZero e]
    (A : Type v) [AddCommGroup A] [Module (ZMod (p ^ e)) A] [Finite A]
    (hann : ∀ a : A, (p ^ (e - 1)) • a = 0) :
    let _ : Module.Finite (ZMod (p ^ e)) A := .of_finite
    minPresDiff (ZMod (p ^ e)) A = 0 := by
  classical
  have hp : p.Prime := Fact.out
  let _ : Module.Finite (ZMod (p ^ e)) A := .of_finite
  let pA := minPresentation (ZMod (p ^ e)) A
  let K := LinearMap.ker pA
  have hK_fin : Finite K := Subtype.finite
  have hK_modfin : Module.Finite (ZMod (p ^ e)) K := .of_finite
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite K
  have he_pos : 0 < e := NeZero.pos e
  have hpow_dvd : p ^ (e - 1) * p = p ^ e := by
    rw [← pow_succ, Nat.sub_add_cancel he_pos]
  let n : ℕ := minGenCount (ZMod (p ^ e)) A
  have hK_pRank : AddCommGroup.pRank K p = n := by
    have hA_tor : AddSubgroup.torsionBy (Fin n → ZMod (p ^ e)) (p : ℤ) ≤
        pA.toAddMonoidHom.ker := by
      intro x hx
      rw [AddSubgroup.torsionBy.nsmul_iff] at hx
      have hx' : p • x = 0 := by simpa using hx
      have hdvd (i : Fin n) : (p ^ (e - 1)) ∣ (x i).val := by
        have hpx : (p : ZMod (p ^ e)) * x i = 0 := by
          have := congrFun hx' i
          simpa [nsmul_eq_mul] using this
        have hmul : p * p ^ (e - 1) = p ^ e := by rw [mul_comm, hpow_dvd]
        exact (ZMod.dvd_val_iff_natCast_mul_eq_zero hmul (x i)).mpr hpx
      choose c hc using hdvd
      have hx_mul : x = (p ^ (e - 1)) • (fun i ↦ (c i : ZMod (p ^ e))) := by
        ext i
        rw [Pi.smul_apply, nsmul_eq_mul, ← ZMod.natCast_zmod_val (x i), hc i, Nat.cast_mul]
      rw [AddMonoidHom.mem_ker, LinearMap.toAddMonoidHom_coe, hx_mul, map_nsmul, hann]
    have htor_eq : AddSubgroup.torsionBy K (p : ℤ) ≃+
        AddSubgroup.torsionBy (Fin n → ZMod (p ^ e)) (p : ℤ) :=
      { toFun := fun ⟨k, hk⟩ ↦ ⟨k.1, by
          rw [AddSubgroup.torsionBy.nsmul_iff] at hk ⊢
          exact Subtype.ext_iff.mp hk⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hA_tor hx⟩, by
          rw [AddSubgroup.torsionBy.nsmul_iff] at hx ⊢
          exact Subtype.ext hx⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    have hcard_tor_free :
        Nat.card (AddSubgroup.torsionBy (Fin n → ZMod (p ^ e)) (p : ℤ)) = p ^ n := by
      have heqv_pi : AddSubgroup.torsionBy (Fin n → ZMod (p ^ e)) (p : ℤ) ≃+
          (Fin n → AddSubgroup.torsionBy (ZMod (p ^ e)) (p : ℤ)) :=
        { toFun := fun ⟨x, hx⟩ i ↦ ⟨x i, by
            rw [AddSubgroup.torsionBy.nsmul_iff] at hx ⊢
            exact congrFun hx i⟩
          invFun := fun f ↦ ⟨fun i ↦ (f i).1, by
            rw [AddSubgroup.torsionBy.nsmul_iff]
            ext i
            exact AddSubgroup.torsionBy.nsmul_iff.mp (f i).2⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl }
      have hmul : p * p ^ (e - 1) = p ^ e := by rw [mul_comm, hpow_dvd]
      have : NeZero (p ^ (e - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      let e_pe : ZMod (p ^ e) ≃+ ZMod (p * p ^ (e - 1)) :=
        (ZMod.ringEquivCongr hmul.symm).toAddEquiv
      have htor_pe : AddSubgroup.torsionBy (ZMod (p ^ e)) (p : ℤ) ≃+
          AddSubgroup.torsionBy (ZMod (p * p ^ (e - 1))) (p : ℤ) :=
        { toFun := fun x ↦ ⟨e_pe x.1, by
            rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul,
              AddSubgroup.torsionBy.nsmul_iff.mp x.2, map_zero]⟩
          invFun := fun y ↦ ⟨e_pe.symm y.1, by
            rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul,
              AddSubgroup.torsionBy.nsmul_iff.mp y.2, map_zero]⟩
          left_inv := fun x ↦ Subtype.ext (e_pe.left_inv x.1)
          right_inv := fun y ↦ Subtype.ext (e_pe.right_inv y.1)
          map_add' := fun x y ↦ Subtype.ext (e_pe.map_add x.1 y.1) }
      have heqv_single : AddSubgroup.torsionBy (ZMod (p ^ e)) (p : ℤ) ≃+ ZMod p :=
        htor_pe.trans (TauCeti.zmodTorsionByEquiv p (p ^ (e - 1))).symm
      rw [Nat.card_congr heqv_pi.toEquiv, Nat.card_pi]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [Nat.card_congr heqv_single.toEquiv, Nat.card_zmod]
    have hpow_pK : p ^ AddCommGroup.pRank K p = p ^ n := by
      rw [← AddCommGroup.card_torsionBy_prime_eq_pow_pRank hp,
        Nat.card_congr htor_eq.toEquiv, hcard_tor_free]
    exact Nat.pow_right_injective hp.two_le hpow_pK
  dsimp only
  change (minGenCount (ZMod (p ^ e)) A : ℤ) - (minGenCount (ZMod (p ^ e)) K : ℤ) = 0
  have hK_eq : minGenCount (ZMod (p ^ e)) K = n :=
    (minGenCount_zmod_pow_eq p e K).trans hK_pRank
  rw [hK_eq, sub_self]

end ZModPow



section FriedmanWashington

private def linearEquiv_zmod_pow_equiv_addAut (p e : ℕ) [Fact p.Prime]
    (A : Type v) [AddCommGroup A] [Module (ZMod (p ^ e)) A] :
    (A ≃ₗ[ZMod (p ^ e)] A) ≃ (AddAut A) :=
  { toFun := fun φ ↦ φ.toAddEquiv
    invFun := fun φ ↦
      { φ with
        map_smul' := fun c a ↦ by
          have : NeZero (p ^ e) := ⟨pow_ne_zero e (Fact.out : p.Prime).ne_zero⟩
          obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective c
          rw [RingHom.id_apply, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
          exact map_nsmul φ.toAddMonoidHom k a }
    left_inv := fun φ ↦ LinearEquiv.ext fun _ ↦ rfl
    right_inv := fun φ ↦ AddEquiv.ext fun _ ↦ rfl }

private lemma natCard_residueField_zmod_pow (p e : ℕ) [Fact p.Prime] [NeZero e] :
    Nat.card (IsLocalRing.ResidueField (ZMod (p ^ e))) = p := by
  let R := ZMod (p ^ e)
  let _ : Field (ZMod p) := ZMod.instField p
  have hr_surj : Function.Surjective (ZMod.castHom (dvd_pow_self p (NeZero.ne e)) (ZMod p)) :=
    ZMod.ringHom_surjective _
  let e_k : IsLocalRing.ResidueField R ≃+* ZMod p :=
    (Ideal.quotEquivOfEq (ker_castHom_pow p e)).trans
      (RingHom.quotientKerEquivOfSurjective hr_surj)
  rw [Nat.card_congr e_k.toEquiv, Nat.card_zmod]

/-- Over `R = ZMod (p ^ e)` (`e ≠ 0`), if `A` is annihilated by `p ^ (e - 1)`, then the
Sawin--Wood weight at `u = 0` equals `cohenLenstraConst p / Nat.card (AddAut A)`. -/
theorem sawinWoodWeight_zmod_pow_zero (p e : ℕ) [Fact p.Prime] [NeZero e]
    (A : Type v) [AddCommGroup A] [Module (ZMod (p ^ e)) A] [Finite A]
    (hann : ∀ a : A, (p ^ (e - 1)) • a = 0) :
    sawinWoodWeight (ZMod (p ^ e)) A 0 =
      PaperLib.NumberTheory.CohenLenstra.cohenLenstraConst p / (Nat.card (AddAut A) : ℝ) := by
  let _ : Module.Finite (ZMod (p ^ e)) A := .of_finite
  rw [sawinWoodWeight_def]
  dsimp only
  rw [minPresDiff_zmod_pow_eq_zero p e A hann,
    Nat.card_congr (linearEquiv_zmod_pow_equiv_addAut p e A),
    natCard_residueField_zmod_pow p e]
  simp only [neg_zero, zpow_zero, one_div, zero_add,
    PaperLib.NumberTheory.CohenLenstra.cohenLenstraConst_def]
  have hprod :
      (∏' j : ℕ, (1 - (p : ℝ) ^ (-(1 + (j : ℤ))))) =
        ∏' k : ℕ, (1 - ((p : ℝ) ^ (k + 1))⁻¹) := by
    congr 1
    ext j
    have : -(1 + (j : ℤ)) = -((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, zpow_neg, zpow_natCast]
  rw [hprod, inv_eq_one_div, mul_comm, one_div, div_eq_mul_inv]

/-- Over `R = ZMod (p ^ e)` (`e ≠ 0`), if `A` is annihilated by `p ^ (e - 1)`, then for any
$u \in \mathbb{N}$ the Sawin--Wood weight equals
`(∏' j : ℕ, (1 - (p : ℝ) ^ (-((u + 1 + j : ℕ) : ℤ)))) /
  ((Nat.card A : ℝ) ^ u * Nat.card (AddAut A))`. -/
theorem sawinWoodWeight_zmod_pow_nonneg (p e : ℕ) [Fact p.Prime] [NeZero e]
    (A : Type v) [AddCommGroup A] [Module (ZMod (p ^ e)) A] [Finite A]
    (hann : ∀ a : A, (p ^ (e - 1)) • a = 0) (u : ℕ) :
    sawinWoodWeight (ZMod (p ^ e)) A u =
      (∏' j : ℕ, (1 - (p : ℝ) ^ (-((u + 1 + j : ℕ) : ℤ)))) /
        ((Nat.card A : ℝ) ^ u * (Nat.card (AddAut A) : ℝ)) := by
  let _ : Module.Finite (ZMod (p ^ e)) A := .of_finite
  rw [sawinWoodWeight_def]
  dsimp only
  rw [minPresDiff_zmod_pow_eq_zero p e A hann,
    Nat.card_congr (linearEquiv_zmod_pow_equiv_addAut p e A),
    natCard_residueField_zmod_pow p e, zero_add, zpow_neg, zpow_natCast]
  have hprod :
      (∏' j : ℕ, (1 - (p : ℝ) ^ (-((u : ℤ) + 1 + (j : ℤ))))) =
        ∏' j : ℕ, (1 - (p : ℝ) ^ (-((u + 1 + j : ℕ) : ℤ))) := by
    refine tprod_congr fun j ↦ ?_
    have hexp : -((u : ℤ) + 1 + (j : ℤ)) = -((u + 1 + j : ℕ) : ℤ) := by push_cast; ring
    rw [hexp]
  rw [hprod, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_comm]

section PadicHaar

/-- Borel measurable space on `ℤ_[p]`, scoped to `Papers.arxiv_2601_10821`. -/
noncomputable scoped instance instMeasurableSpacePadicInt (p : ℕ) [Fact p.Prime] :
    MeasurableSpace ℤ_[p] :=
  borel ℤ_[p]

/-- Borel space instance on `ℤ_[p]`, scoped to `Papers.arxiv_2601_10821`. -/
scoped instance instBorelSpacePadicInt (p : ℕ) [Fact p.Prime] : BorelSpace ℤ_[p] :=
  ⟨rfl⟩

/-- Canonical i.i.d. Haar probability measure on `Matrix (Fin n) (Fin m) ℤ_[p]`. -/
noncomputable def padicMatrixHaarProb (p n m : ℕ) [Fact p.Prime] :
    MeasureTheory.Measure (Matrix (Fin n) (Fin m) ℤ_[p]) :=
  (MeasureTheory.Measure.pi fun _ : Fin n ↦
    MeasureTheory.Measure.pi fun _ : Fin m ↦
      PaperLib.NumberTheory.CohenLenstra.padicIntHaarProb p).map Matrix.of

/-- Unfolding formula for `padicMatrixHaarProb`. -/
lemma padicMatrixHaarProb_def (p n m : ℕ) [Fact p.Prime] :
    padicMatrixHaarProb p n m =
      (MeasureTheory.Measure.pi fun _ : Fin n ↦
        MeasureTheory.Measure.pi fun _ : Fin m ↦
          PaperLib.NumberTheory.CohenLenstra.padicIntHaarProb p).map Matrix.of :=
  rfl

/-- `padicMatrixHaarProb p n m` is a probability measure. -/
instance instIsProbabilityMeasure_padicMatrixHaarProb (p n m : ℕ) [Fact p.Prime] :
    MeasureTheory.IsProbabilityMeasure (padicMatrixHaarProb p n m) := by
  rw [padicMatrixHaarProb_def]
  infer_instance

/-- For square `n × n` matrices, `padicMatrixHaarProb p n n` agrees with
`PaperLib.NumberTheory.CohenLenstra.padicMatrixHaarProb p n`. -/
theorem padicMatrixHaarProb_square_eq (p n : ℕ) [Fact p.Prime] :
    padicMatrixHaarProb p n n = PaperLib.NumberTheory.CohenLenstra.padicMatrixHaarProb p n := by
  rw [padicMatrixHaarProb_def, PaperLib.NumberTheory.CohenLenstra.padicMatrixHaarProb_def,
    Matrix.coe_ofMeasurableEquiv]

private lemma exists_pow_smul_eq_zero_of_finite (p : ℕ) [Fact p.Prime]
    (A : Type v) [AddCommGroup A] [Module ℤ_[p] A] [Finite A] :
    ∃ r : ℕ, ∀ a : A, (p ^ r) • a = 0 := by
  have hp : p.Prime := Fact.out
  let N := Nat.card A
  have hN_ne : N ≠ 0 := Nat.card_pos.ne'
  let r : ℕ := N.factorization p
  let m : ℕ := N / p ^ r
  have hm_mul : p ^ r * m = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have hm_coprime : p.Coprime m := Nat.coprime_ordCompl hp hN_ne
  have hm_unit : IsUnit (m : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact hm_coprime
  refine ⟨r, fun a ↦ ?_⟩
  have hN_smul : N • a = 0 := by
    obtain ⟨k, hk⟩ := addOrderOf_dvd_natCard a
    dsimp [N]
    rw [hk, mul_nsmul', nsmul_left_comm, addOrderOf_nsmul_eq_zero, smul_zero]
  have hm_smul : (m : ℤ_[p]) • ((p ^ r) • a) = 0 := by
    rw [Nat.cast_smul_eq_nsmul, ← mul_nsmul', mul_comm, hm_mul]
    exact hN_smul
  exact (hm_unit.smul_eq_zero).mp hm_smul

private lemma zmodPow_smul_eq (p e : ℕ) [Fact p.Prime]
    (A : Type v) [AddCommGroup A] [Module ℤ_[p] A]
    (hann : ∀ a : A, (p ^ e) • a = 0)
    (x : ℤ_[p]) (a : A) :
    let _ : Module (ZMod (p ^ e)) A := AddCommGroup.zmodModule hann
    (PadicInt.toZModPow e x) • a = x • a := by
  let _ : Module (ZMod (p ^ e)) A := AddCommGroup.zmodModule hann
  have hpe_ne : p ^ e ≠ 0 := pow_ne_zero e (Fact.out : p.Prime).ne_zero
  have _ : NeZero (p ^ e) := ⟨hpe_ne⟩
  have hsub : x - (x.appr e : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ e} := PadicInt.appr_spec e x
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hsub
  have hx_eq : x = (x.appr e : ℤ_[p]) + y * (p : ℤ_[p]) ^ e := by
    rw [mul_comm, ← hy]; ring
  have happr : (PadicInt.toZModPow e x) = (x.appr e : ZMod (p ^ e)) := rfl
  change (PadicInt.toZModPow e x) • a = x • a
  rw [happr, Nat.cast_smul_eq_nsmul]
  conv_rhs => rw [hx_eq, add_smul, Nat.cast_smul_eq_nsmul, mul_smul, ← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul, smul_comm, hann, add_zero]

private lemma mem_range_mulVecLin_zmodPow_iff {p e n m : ℕ} [Fact p.Prime]
    (M : Matrix (Fin n) (Fin m) ℤ_[p]) (v : Fin n → ℤ_[p]) :
    (fun i ↦ PadicInt.toZModPow e (v i)) ∈
        LinearMap.range (M.map (PadicInt.toZModPow e)).mulVecLin ↔
      ∃ u ∈ LinearMap.range M.mulVecLin,
        ∀ i, v i - u i ∈ Ideal.span {(p : ℤ_[p]) ^ e} := by
  let π : ℤ_[p] →+* ZMod (p ^ e) := PadicInt.toZModPow e
  have hπ_surj : Function.Surjective π := ZMod.ringHom_surjective π
  constructor
  · rintro ⟨x, hx⟩
    choose y hy using fun j ↦ hπ_surj (x j)
    refine ⟨M.mulVecLin y, ⟨y, rfl⟩, fun i ↦ ?_⟩
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
    have hxi : ((M.map π) *ᵥ x) i = π (v i) := congrFun hx i
    have hmy : π ((M *ᵥ y) i) = ((M.map π) *ᵥ (fun j ↦ π (y j))) i :=
      RingHom.map_mulVec π M y i
    have hpiy : (fun j ↦ π (y j)) = x := funext hy
    rw [Matrix.mulVecLin_apply, hmy, hpiy]
    exact hxi.symm
  · rintro ⟨u, ⟨y, rfl⟩, hy⟩
    refine ⟨fun j ↦ π (y j), funext fun i ↦ ?_⟩
    have hsub := hy i
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at hsub
    have hmy : π ((M *ᵥ y) i) = ((M.map π) *ᵥ (fun j ↦ π (y j))) i :=
      RingHom.map_mulVec π M y i
    rw [Matrix.mulVecLin_apply] at hsub ⊢
    change ((M.map π) *ᵥ (fun j ↦ π (y j))) i = π (v i)
    rw [← hmy, hsub]

private lemma linearEquiv_coker_zmodPow_iff (p e : ℕ) [Fact p.Prime] [NeZero e]
    (A : Type v) [AddCommGroup A] [Module ℤ_[p] A]
    (hann_prev : ∀ a : A, (p ^ (e - 1)) • a = 0)
    (hann : ∀ a : A, (p ^ e) • a = 0)
    {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ_[p]) :
    let _ : Module (ZMod (p ^ e)) A := AddCommGroup.zmodModule hann
    Nonempty (((Fin n → ℤ_[p]) ⧸ LinearMap.range M.mulVecLin) ≃ₗ[ℤ_[p]] A) ↔
      Nonempty (((Fin n → ZMod (p ^ e)) ⧸
        LinearMap.range (M.map (PadicInt.toZModPow e)).mulVecLin) ≃ₗ[ZMod (p ^ e)] A) := by
  classical
  let _ : Module (ZMod (p ^ e)) A := AddCommGroup.zmodModule hann
  let π : ℤ_[p] →+* ZMod (p ^ e) := PadicInt.toZModPow e
  have hπ_surj : Function.Surjective π := ZMod.ringHom_surjective π
  have hcompat : ∀ (x : ℤ_[p]) (a : A), π x • a = x • a :=
    zmodPow_smul_eq p e A hann
  let M_bar : Matrix (Fin n) (Fin m) (ZMod (p ^ e)) := M.map π
  let C := (Fin n → ℤ_[p]) ⧸ LinearMap.range M.mulVecLin
  let D := (Fin n → ZMod (p ^ e)) ⧸ LinearMap.range M_bar.mulVecLin
  let qπ : (Fin n → ℤ_[p]) →+ D :=
    { toFun := fun v ↦ Submodule.Quotient.mk (fun i ↦ π (v i))
      map_zero' := by simp [map_zero]; rfl
      map_add' := fun u v ↦ by
        change Submodule.Quotient.mk (fun i ↦ π (u i + v i)) =
          Submodule.Quotient.mk (fun i ↦ π (u i)) + Submodule.Quotient.mk (fun i ↦ π (v i))
        rw [← Submodule.Quotient.mk_add]
        congr 1
        ext i
        exact map_add π (u i) (v i) }
  have hqπ_smul (c : ℤ_[p]) (v : Fin n → ℤ_[p]) : qπ (c • v) = π c • qπ v := by
    change Submodule.Quotient.mk (fun i ↦ π (c * v i)) =
      π c • Submodule.Quotient.mk (fun i ↦ π (v i))
    rw [← Submodule.Quotient.mk_smul]
    congr 1
    ext i
    exact map_mul π c (v i)
  have hqπ_surj : Function.Surjective qπ := by
    intro d
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ d
    choose v hv using fun i ↦ hπ_surj (w i)
    refine ⟨v, ?_⟩
    change Submodule.Quotient.mk (fun i ↦ π (v i)) = Submodule.Quotient.mk w
    congr 1
    exact funext hv
  have hqπ_ker_iff (v : Fin n → ℤ_[p]) :
      qπ v = 0 ↔ v ∈ LinearMap.range M.mulVecLin ⊔
        Ideal.span {(p : ℤ_[p]) ^ e} • (⊤ : Submodule ℤ_[p] (Fin n → ℤ_[p])) := by
    change Submodule.Quotient.mk (fun i ↦ π (v i)) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, mem_range_mulVecLin_zmodPow_iff]
    constructor
    · rintro ⟨u, hu, hvu⟩
      have hsub_mem : v - u ∈
          Ideal.span {(p : ℤ_[p]) ^ e} • (⊤ : Submodule ℤ_[p] (Fin n → ℤ_[p])) :=
        smul_single_mem_ideal_smul_top (v - u) fun i ↦ hvu i
      rw [Submodule.mem_sup]
      exact ⟨u, hu, v - u, hsub_mem, by simp⟩
    · intro hv
      rw [Submodule.mem_sup] at hv
      obtain ⟨u, hu, w, hw, rfl⟩ := hv
      refine ⟨u, hu, fun i ↦ ?_⟩
      rw [Pi.add_apply, add_sub_cancel_left]
      refine Submodule.smul_induction_on hw ?_ ?_
      · intro r hr z _
        exact Ideal.mul_mem_right (z i) _ hr
      · intro a b ha hb
        exact Ideal.add_mem _ ha hb
  let P : Submodule ℤ_[p] C := Ideal.span {(p : ℤ_[p]) ^ e} • (⊤ : Submodule ℤ_[p] C)
  have hP_le : (LinearMap.range M.mulVecLin).toAddSubgroup ≤ qπ.ker := by
    intro v hv
    rw [AddMonoidHom.mem_ker, hqπ_ker_iff]
    exact Submodule.mem_sup_left hv
  let qC : C →+ D := QuotientAddGroup.lift (LinearMap.range M.mulVecLin).toAddSubgroup qπ hP_le
  have hqC_surj : Function.Surjective qC := by
    intro d
    obtain ⟨v, rfl⟩ := hqπ_surj d
    exact ⟨Submodule.Quotient.mk v, rfl⟩
  have hqC_smul (c : ℤ_[p]) (x : C) : qC (c • x) = π c • qC x := by
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
    change qπ (c • v) = π c • qπ v
    exact hqπ_smul c v
  have hqC_ker (x : C) : qC x = 0 ↔ x ∈ P := by
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
    change qπ v = 0 ↔ Submodule.Quotient.mk v ∈ P
    rw [hqπ_ker_iff]
    constructor
    · intro hv
      rw [Submodule.mem_sup] at hv
      obtain ⟨u, hu, w, hw, rfl⟩ := hv
      have hu0 : (Submodule.Quotient.mk u : C) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hu
      have hmk : (Submodule.Quotient.mk (u + w) : C) = Submodule.Quotient.mk w := by
        rw [Submodule.Quotient.mk_add, hu0, zero_add]
      rw [hmk]
      have hmem : (LinearMap.range M.mulVecLin).mkQ w ∈
          Submodule.map (LinearMap.range M.mulVecLin).mkQ
            (Ideal.span {(p : ℤ_[p]) ^ e} • (⊤ : Submodule ℤ_[p] (Fin n → ℤ_[p]))) := ⟨w, hw, rfl⟩
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ] at hmem
      exact hmem
    · intro hx
      have hx' : (LinearMap.range M.mulVecLin).mkQ v ∈
          Submodule.map (LinearMap.range M.mulVecLin).mkQ
            (Ideal.span {(p : ℤ_[p]) ^ e} • (⊤ : Submodule ℤ_[p] (Fin n → ℤ_[p]))) := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
        exact hx
      obtain ⟨w, hw, hwk⟩ := hx'
      have hsub : v - w ∈ LinearMap.range M.mulVecLin := by
        rw [← Submodule.Quotient.eq]
        exact hwk.symm
      rw [show v = (v - w) + w by ring]
      exact Submodule.add_mem_sup hsub hw
  constructor
  · rintro ⟨φ⟩
    have hC_ann : ∀ x : C, (p ^ e) • x = 0 := fun x ↦ by
      apply φ.injective
      rw [map_nsmul, map_zero]
      exact hann (φ x)
    have hP_bot : P = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro r hr y _
        obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hr
        rw [mul_comm, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hC_ann, smul_zero]
      · intro a b ha hb
        rw [ha, hb, add_zero]
    have hqC_bij : Function.Bijective qC := by
      refine ⟨(injective_iff_map_eq_zero qC).mpr fun x hx ↦ ?_, hqC_surj⟩
      rw [hqC_ker, hP_bot, Submodule.mem_bot] at hx
      exact hx
    let eqCD := AddEquiv.ofBijective qC hqC_bij
    refine ⟨{ eqCD.symm.trans φ.toAddEquiv with
      map_smul' := fun r d ↦ by
        obtain ⟨c, rfl⟩ := hπ_surj r
        obtain ⟨x, rfl⟩ := hqC_surj d
        have h1 : eqCD.symm (π c • qC x) = c • x := by
          apply eqCD.injective
          change qC (eqCD.symm (π c • qC x)) = qC (c • x)
          rw [show qC (eqCD.symm (π c • qC x)) = π c • qC x from eqCD.apply_symm_apply _,
            hqC_smul c x]
        change φ (eqCD.symm (π c • qC x)) = π c • φ (eqCD.symm (qC x))
        rw [h1, show eqCD.symm (qC x) = x from eqCD.symm_apply_apply x, map_smul,
          hcompat c (φ x)] }⟩
  · rintro ⟨ψ⟩
    have hD_ann : ∀ d : D, (p ^ (e - 1)) • d = 0 := fun d ↦ by
      apply ψ.injective
      rw [map_nsmul, map_zero]
      exact hann_prev (ψ d)
    let N : Submodule ℤ_[p] C :=
      Ideal.span {(p : ℤ_[p]) ^ (e - 1)} • (⊤ : Submodule ℤ_[p] C)
    have hN_le_P : N ≤ P := by
      intro x hx
      rw [← hqC_ker]
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro r hr y _
        obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hr
        rw [mul_comm, mul_smul, hqC_smul, hqC_smul, ← Nat.cast_pow, map_natCast,
          Nat.cast_smul_eq_nsmul, hD_ann, smul_zero]
      · intro a b ha hb
        rw [map_add, ha, hb, add_zero]
    have hP_eq : P = Ideal.span {(p : ℤ_[p])} • N := by
      change Ideal.span {(p : ℤ_[p]) ^ e} • (⊤ : Submodule ℤ_[p] C) =
        Ideal.span {(p : ℤ_[p])} • (Ideal.span {(p : ℤ_[p]) ^ (e - 1)} • (⊤ : Submodule ℤ_[p] C))
      rw [← Submodule.mul_smul, Ideal.span_singleton_mul_span_singleton]
      have hpow : (p : ℤ_[p]) * (p : ℤ_[p]) ^ (e - 1) = (p : ℤ_[p]) ^ e := by
        rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos e)]
      rw [hpow]
    have hN_le : N ≤ IsLocalRing.maximalIdeal ℤ_[p] • N := by
      rw [PadicInt.maximalIdeal_eq_span_p, ← hP_eq]
      exact hN_le_P
    have hC_fin : Module.Finite ℤ_[p] C :=
      Module.Finite.of_surjective (LinearMap.range M.mulVecLin).mkQ (Submodule.mkQ_surjective _)
    have hN_fg : N.FG := IsNoetherian.noetherian N
    have hN_bot : N = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson
      (IsLocalRing.maximalIdeal ℤ_[p]) N hN_fg hN_le
      (IsLocalRing.ringJacobson_eq_maximalIdeal ℤ_[p]).ge
    have hP_bot : P = ⊥ := by
      rw [hP_eq, hN_bot, Submodule.smul_bot]
    have hqC_bij : Function.Bijective qC := by
      refine ⟨(injective_iff_map_eq_zero qC).mpr fun x hx ↦ ?_, hqC_surj⟩
      rw [hqC_ker, hP_bot, Submodule.mem_bot] at hx
      exact hx
    let eqCD := AddEquiv.ofBijective qC hqC_bij
    refine ⟨{ eqCD.trans ψ.toAddEquiv with
      map_smul' := fun c x ↦ by
        change ψ (qC (c • x)) = c • ψ (qC x)
        rw [hqC_smul, map_smul, hcompat c (ψ (qC x))] }⟩

private lemma measurableSet_zmod_matrix {n m k : ℕ} [NeZero k]
    (S : Set (Matrix (Fin n) (Fin m) (ZMod k))) : MeasurableSet S := by
  rw [← (Matrix.ofMeasurableEquiv (Fin n) (Fin m) (ZMod k)).measurableSet_preimage]
  exact Set.Finite.measurableSet (Set.toFinite _)

private lemma map_padicMatrixHaarProb_toZModPow (p e n m : ℕ) [Fact p.Prime] :
    (padicMatrixHaarProb p n m).map (Matrix.map · (PadicInt.toZModPow (p := p) e)) =
      (haarMatrixPMF (ZMod (p ^ e)) n m).toMeasure := by
  let π : ℤ_[p] →+* ZMod (p ^ e) := PadicInt.toZModPow e
  have hπ_meas : Measurable π := PaperLib.NumberTheory.CohenLenstra.measurable_toZModPow p e
  have hmap_meas : Measurable (Matrix.map · π : Matrix (Fin n) (Fin m) ℤ_[p] →
      Matrix (Fin n) (Fin m) (ZMod (p ^ e))) :=
    Matrix.measurable_iff.mpr fun i j ↦
      hπ_meas.comp (Matrix.measurable_apply (i := i) (j := j))
  let μ_col : MeasureTheory.Measure (Fin m → ℤ_[p]) :=
    MeasureTheory.Measure.pi fun _ : Fin m ↦ PaperLib.NumberTheory.CohenLenstra.padicIntHaarProb p
  let μ_mat : MeasureTheory.Measure (Fin n → Fin m → ℤ_[p]) :=
    MeasureTheory.Measure.pi fun _ : Fin n ↦ μ_col
  have hpi_map : (PaperLib.NumberTheory.CohenLenstra.padicIntHaarProb p).map π =
      (uniformOfFinite (ZMod (p ^ e))).toMeasure := by
    have _ : NeZero (p ^ e) := ⟨pow_ne_zero e (Fact.out : p.Prime).ne_zero⟩
    refine MeasureTheory.Measure.ext_of_singleton fun a ↦ ?_
    rw [PaperLib.NumberTheory.CohenLenstra.map_toZModPow_padicIntHaarProb_singleton,
      PMF.toMeasure_apply_singleton _ a (MeasurableSet.singleton a),
      uniformOfFinite_apply, Nat.card_zmod, Nat.cast_pow]
  have hcol_map :
      μ_col.map (fun v j ↦ π (v j)) =
        (iidVecPMF m (uniformOfFinite (ZMod (p ^ e)))).toMeasure := by
    rw [MeasureTheory.Measure.pi_map_pi (fun _ ↦ hπ_meas.aemeasurable)]
    have hmap_eq :
        (fun _ : Fin m ↦ (PaperLib.NumberTheory.CohenLenstra.padicIntHaarProb p).map π) =
        fun _ : Fin m ↦ (uniformOfFinite (ZMod (p ^ e))).toMeasure :=
      funext fun _ ↦ hpi_map
    rw [hmap_eq]
    refine MeasureTheory.Measure.ext_of_singleton fun w ↦ ?_
    rw [MeasureTheory.Measure.pi_singleton,
      PMF.toMeasure_apply_singleton _ w (MeasurableSet.singleton w), iidVecPMF_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ (w j) (MeasurableSet.singleton (w j)),
      uniformOfFinite_apply]
  have hrow_map :
      μ_mat.map (fun f i j ↦ π (f i j)) =
        (iidVecPMF n (iidVecPMF m (uniformOfFinite (ZMod (p ^ e))))).toMeasure := by
    have hpi :
        μ_mat.map (fun f i j ↦ π (f i j)) =
          MeasureTheory.Measure.pi fun _ : Fin n ↦ μ_col.map (fun v j ↦ π (v j)) :=
      MeasureTheory.Measure.pi_map_pi (fun _ ↦ (Measurable.of_eval fun j ↦
        hπ_meas.comp (measurable_pi_apply j)).aemeasurable)
    rw [hpi]
    have hrow_eq : (fun _ : Fin n ↦ μ_col.map (fun v j ↦ π (v j))) =
        fun _ : Fin n ↦ (iidVecPMF m (uniformOfFinite (ZMod (p ^ e)))).toMeasure :=
      funext fun _ ↦ hcol_map
    rw [hrow_eq]
    refine MeasureTheory.Measure.ext_of_singleton fun g ↦ ?_
    rw [MeasureTheory.Measure.pi_singleton,
      PMF.toMeasure_apply_singleton _ g (MeasurableSet.singleton g), iidVecPMF_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ (g i) (MeasurableSet.singleton (g i))]
  have hmeas_mat : Measurable (fun f : Fin n → Fin m → ℤ_[p] ↦ fun i j ↦ π (f i j)) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      hπ_meas.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
  rw [padicMatrixHaarProb_def, MeasureTheory.Measure.map_map hmap_meas
    (Matrix.measurable_of (Fin n) (Fin m) ℤ_[p])]
  have hcomp :
      ((Matrix.map · π : Matrix (Fin n) (Fin m) ℤ_[p] →
          Matrix (Fin n) (Fin m) (ZMod (p ^ e))) ∘ Matrix.of) =
        Matrix.of ∘ (fun (f : Fin n → Fin m → ℤ_[p]) i j ↦ π (f i j)) := rfl
  rw [hcomp, ← MeasureTheory.Measure.map_map (Matrix.measurable_of (Fin n) (Fin m) (ZMod (p ^ e)))
    hmeas_mat, hrow_map,
    PMF.toMeasure_map _ _ (Matrix.measurable_of (Fin n) (Fin m) (ZMod (p ^ e)))]
  rfl

/-- **Friedman--Washington rectangular Haar theorem over `ℤ_[p]`**:
for any prime `p`, any finite `ℤ_[p]`-module `A`, and any $u \in \mathbb{N}$, the Haar probability
that an $n \times (n + u)$ random matrix over `ℤ_[p]` has cokernel isomorphic to `A` converges
as $n \to \infty$ to
`(∏' j : ℕ, (1 - (p : ℝ) ^ (-((u + 1 + j : ℕ) : ℤ)))) /`
`((Nat.card A : ℝ) ^ u * Nat.card (AddAut A))`. -/
theorem tendsto_padicMatrix_coker_prob (p : ℕ) [Fact p.Prime]
    (A : Type v) [AddCommGroup A] [Module ℤ_[p] A] [Finite A] (u : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦
        ((padicMatrixHaarProb p n (n + u)).real
          {M : Matrix (Fin n) (Fin (n + u)) ℤ_[p] |
            Nonempty (((Fin n → ℤ_[p]) ⧸ LinearMap.range M.mulVecLin) ≃ₗ[ℤ_[p]] A)}))
      Filter.atTop
      (nhds ((∏' j : ℕ, (1 - (p : ℝ) ^ (-((u + 1 + j : ℕ) : ℤ)))) /
        ((Nat.card A : ℝ) ^ u * (Nat.card (AddAut A) : ℝ)))) := by
  classical
  obtain ⟨r, hr⟩ := exists_pow_smul_eq_zero_of_finite p A
  let e : ℕ := r + 1
  have _ : NeZero e := ⟨Nat.succ_ne_zero r⟩
  have _ : NeZero (p ^ e) := ⟨pow_ne_zero e (Fact.out : p.Prime).ne_zero⟩
  have hann_prev : ∀ a : A, (p ^ (e - 1)) • a = 0 := hr
  have hann : ∀ a : A, (p ^ e) • a = 0 := fun a ↦ by
    rw [show e = r + 1 from rfl, pow_succ', mul_nsmul', hr a, smul_zero]
  let _ : Module (ZMod (p ^ e)) A := AddCommGroup.zmodModule hann
  have _ : Module.Finite (ZMod (p ^ e)) A := .of_finite
  let π : ℤ_[p] →+* ZMod (p ^ e) := PadicInt.toZModPow e
  have hπ_meas : Measurable π := PaperLib.NumberTheory.CohenLenstra.measurable_toZModPow p e
  let S : ∀ n : ℕ, Set (Matrix (Fin n) (Fin (n + u)) (ZMod (p ^ e))) := fun n ↦
    {M_bar |
      Nonempty (((Fin n → ZMod (p ^ e)) ⧸ LinearMap.range M_bar.mulVecLin) ≃ₗ[ZMod (p ^ e)] A)}
  have hprob_eq (n : ℕ) :
      (padicMatrixHaarProb p n (n + u)).real
          {M : Matrix (Fin n) (Fin (n + u)) ℤ_[p] |
            Nonempty (((Fin n → ℤ_[p]) ⧸ LinearMap.range M.mulVecLin) ≃ₗ[ℤ_[p]] A)} =
        ((haarMatrixPMF (ZMod (p ^ e)) n (n + u)).map
            (matrixCokerClass (R := ZMod (p ^ e)))).toProbDist
          (@FinModIsoClass.of (ZMod (p ^ e)) _ A _ (AddCommGroup.zmodModule hann)
            (Module.Finite.of_finite (R := ZMod (p ^ e)) (M := A))) := by
    have hmap_meas : Measurable (Matrix.map · π : Matrix (Fin n) (Fin (n + u)) ℤ_[p] →
        Matrix (Fin n) (Fin (n + u)) (ZMod (p ^ e))) :=
      Matrix.measurable_iff.mpr fun i j ↦
        hπ_meas.comp (Matrix.measurable_apply (i := i) (j := j))
    have hpre :
        {M : Matrix (Fin n) (Fin (n + u)) ℤ_[p] |
          Nonempty (((Fin n → ℤ_[p]) ⧸ LinearMap.range M.mulVecLin) ≃ₗ[ℤ_[p]] A)} =
          (Matrix.map · π) ⁻¹' (S n) := by
      ext M
      exact linearEquiv_coker_zmodPow_iff p e A hann_prev hann M
    rw [hpre, MeasureTheory.Measure.real_def,
      ← MeasureTheory.Measure.map_apply hmap_meas (measurableSet_zmod_matrix (S n)),
      map_padicMatrixHaarProb_toZModPow p e n (n + u)]
    let _ := Fintype.ofFinite (ZMod (p ^ e))
    have hpmf_meas :
        (haarMatrixPMF (ZMod (p ^ e)) n (n + u)).toMeasure (S n) =
          ((haarMatrixPMF (ZMod (p ^ e)) n (n + u)).map
              (matrixCokerClass (R := ZMod (p ^ e))))
            (@FinModIsoClass.of (ZMod (p ^ e)) _ A _ (AddCommGroup.zmodModule hann)
              (Module.Finite.of_finite (R := ZMod (p ^ e)) (M := A))) := by
      rw [PMF.toMeasure_apply _ (measurableSet_zmod_matrix (S n)), PMF.map_apply,
        tsum_fintype, tsum_fintype]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      change (if M ∈ S n then haarMatrixPMF (ZMod (p ^ e)) n (n + u) M else 0) =
        if (@FinModIsoClass.of (ZMod (p ^ e)) _ A _ (AddCommGroup.zmodModule hann)
            (Module.Finite.of_finite (R := ZMod (p ^ e)) (M := A))) =
            matrixCokerClass M then
          haarMatrixPMF (ZMod (p ^ e)) n (n + u) M else 0
      have hiff : M ∈ S n ↔
          (@FinModIsoClass.of (ZMod (p ^ e)) _ A _ (AddCommGroup.zmodModule hann)
            (Module.Finite.of_finite (R := ZMod (p ^ e)) (M := A))) =
            matrixCokerClass M := by
        rw [eq_comm, matrixCokerClass_eq_of_iff]
        rfl
      simp only [hiff]
    rw [hpmf_meas, PMF.toProbDist_apply]
  simp_rw [hprob_eq]
  have ht := tendsto_haarMatrix_coker_prob (ZMod (p ^ e)) A (u : ℤ)
  rw [sawinWoodWeight_zmod_pow_nonneg p e A hann_prev u] at ht
  refine ht.congr fun n ↦ ?_
  have htoNat : Int.toNat ((n : ℤ) + (u : ℤ)) = n + u := by omega
  rw [htoNat]

/-- **Friedman--Washington square Haar theorem over `ℤ_[p]`**:
for any prime `p` and any finite `ℤ_[p]`-module `A`, the Haar probability that an $n \times n$
random matrix over `ℤ_[p]` has cokernel isomorphic to `A` converges as $n \to \infty$ to
`cohenLenstraConst p / Nat.card (AddAut A)`. -/
theorem tendsto_padicMatrix_coker_prob_zero (p : ℕ) [Fact p.Prime]
    (A : Type v) [AddCommGroup A] [Module ℤ_[p] A] [Finite A] :
    Filter.Tendsto (fun n : ℕ ↦
        ((PaperLib.NumberTheory.CohenLenstra.padicMatrixHaarProb p n).real
          {M : Matrix (Fin n) (Fin n) ℤ_[p] |
            Nonempty (((Fin n → ℤ_[p]) ⧸ LinearMap.range M.mulVecLin) ≃ₗ[ℤ_[p]] A)}))
      Filter.atTop
      (nhds (PaperLib.NumberTheory.CohenLenstra.cohenLenstraConst p /
        (Nat.card (AddAut A) : ℝ))) := by
  have ht := tendsto_padicMatrix_coker_prob p A 0
  simp only [pow_zero, one_mul] at ht
  have hconst :
      (∏' j : ℕ, (1 - (p : ℝ) ^ (-((0 + 1 + j : ℕ) : ℤ)))) / (Nat.card (AddAut A) : ℝ) =
        PaperLib.NumberTheory.CohenLenstra.cohenLenstraConst p / (Nat.card (AddAut A) : ℝ) := by
    rw [PaperLib.NumberTheory.CohenLenstra.cohenLenstraConst_def]
    congr 1
    refine tprod_congr fun j ↦ ?_
    have hexp : -((0 + 1 + j : ℕ) : ℤ) = -((j + 1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast]
  rw [← hconst]
  refine ht.congr fun n ↦ ?_
  rw [← padicMatrixHaarProb_square_eq]
  rfl

end PadicHaar

end FriedmanWashington

end Papers.arxiv_2601_10821
