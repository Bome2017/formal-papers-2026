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

public import Papers.arxiv_2601_10821.Universality
public import TauCeti.Algebra.DualNumber.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.ZMod.LocalRing

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Counterexample and Joint Non-Vacuity Witness for Universality

This module complements `Papers.arxiv_2601_10821.Universality` with:
1. A counterexample on the non-field finite local ring $\mathbb{F}_4[\varepsilon]/(\varepsilon^2)$
   showing that literal `NotSubringCosetSupported` is not invariant under multiplication by units
   and does not suffice for the qualitative or quantitative column-swapping estimate.
2. An intended-domain joint non-vacuity witness on the non-field finite local ring
   $\mathbb{Z}/4\mathbb{Z}$ with non-uniform $\mathrm{Bernoulli}(1/2)$ entries, where all
   hypotheses of the main universality theorem and its corollaries hold simultaneously with
   $\mathrm{maxL2LinfBound}(\mathbb{Z}/4\mathbb{Z}, \mu) = \sqrt{2}/2 < 3/4 < 1$.

## Main declarations

- `isLocalRing_dualNumber_of_field`, `finite_dualNumber_of_finite`, `f4Gen`, `dualZMod2ToF4`,
  `affineSubringCounterexamplePMF`, `counterexample_notSubringCosetSupported_insufficient`:
  counterexample on $\mathbb{F}_4[\varepsilon]/(\varepsilon^2)$ refuting unit-scaling invariance
  of `NotSubringCosetSupported` and the column-swapping estimate under that literal condition.
- `bernoulliZMod4`, `nonvacuity_witness_zmod4_bernoulli`: joint non-vacuity witness on
  $\mathbb{Z}/4\mathbb{Z}$.

## Source correspondence

- `Main_File.tex` (lines 188–190, 436–438, 1503–1505):
  `counterexample_notSubringCosetSupported_insufficient`.

## Formalization notes

- `Main_File.tex` (lines 188–190, 436–438, 1503–1505): `NotSubringCosetSupported` (not supported on
  a translate of a proper subring) is not invariant under multiplication by units and does not
  suffice for `thm:qualtheorem` or `thm:quantheorem`;
  `counterexample_notSubringCosetSupported_insufficient` exhibits a counterexample on
  $\mathbb{F}_4[\varepsilon]/(\varepsilon^2)$ with column-swapping expectation at least $3/2$ for
  every $n \ge 1$ at $u = -1$. Replacing the condition by `NotAffineSubringSupported` yields all
  main theorems.
-/

public section

open scoped BigOperators ENNReal Matrix

universe u

namespace Papers.arxiv_2601_10821

/-! ### 1. Counterexample: insufficiency of literal `NotSubringCosetSupported` -/

section SubringCosetCounterexample

/-- Dual numbers over any field form a local ring, with unique maximal ideal `(ε)`. -/
theorem isLocalRing_dualNumber_of_field {K : Type*} [Field K] : IsLocalRing (DualNumber K) := by
  have hnt : Nontrivial (DualNumber K) := ⟨⟨0, 1, by
    intro h; exact zero_ne_one (α := K) (congrArg TrivSqZeroExt.fst h)⟩⟩
  have hunit : ∀ x : DualNumber K, IsUnit x ↔ x.fst ≠ 0 := fun x ↦ by
    constructor
    · rintro ⟨u, rfl⟩ h0
      have h1 : ((u : DualNumber K) * (u⁻¹ : (DualNumber K)ˣ)).fst = 1 := by
        rw [Units.mul_inv]; rfl
      rw [TrivSqZeroExt.fst_mul, h0, zero_mul] at h1
      exact zero_ne_one h1
    · intro hx
      refine ⟨⟨x, TrivSqZeroExt.inl x.fst⁻¹ + TrivSqZeroExt.inr (-(x.fst⁻¹ * x.fst⁻¹ * x.snd)),
        ?_, ?_⟩, rfl⟩
      · ext
        · simp [hx]
        · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
            TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.snd_one]
          field_simp [hx]
          ring
      · ext
        · simp [hx]
        · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
            TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.snd_one]
          field_simp [hx]
          ring
  refine IsLocalRing.of_nonunits_add fun a b ha hb ↦ ?_
  rw [mem_nonunits_iff, hunit] at ha hb ⊢
  push Not at ha hb ⊢
  rw [TrivSqZeroExt.fst_add, ha, hb, add_zero]

/-- Dual numbers over a finite ring form a finite ring. -/
theorem finite_dualNumber_of_finite {R : Type*} [Finite R] : Finite (DualNumber R) :=
  Finite.of_equiv (R × R)
    { toFun := fun p ↦ (p.1, p.2)
      invFun := fun x ↦ (x.fst, x.snd)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma natCard_dualNumber {R : Type*} :
    Nat.card (DualNumber R) = Nat.card R * Nat.card R := by
  let e : DualNumber R ≃ R × R :=
    { toFun := fun x ↦ (x.fst, x.snd)
      invFun := fun p ↦ (p.1, p.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod]

private lemma natCard_f4 : Nat.card (GaloisField 2 2) = 4 := by
  have h := GaloisField.card (p := 2) (n := 2) (by norm_num)
  norm_num at h
  exact h

private lemma exists_f4Gen : ∃ α : GaloisField 2 2, α ≠ 0 ∧ α ≠ 1 := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, natCard_f4]
  have hlt : ({(0 : GaloisField 2 2), 1} : Finset (GaloisField 2 2)).card <
      (Finset.univ : Finset (GaloisField 2 2)).card := by
    rw [Finset.card_univ, hcard]
    exact Finset.card_le_two.trans_lt (by norm_num)
  obtain ⟨α, _, hα⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
  exact ⟨α, hα.1, hα.2⟩

/-- A fixed element $\alpha \in \mathbb{F}_4 \setminus \mathbb{F}_2$ generating
$\mathbb{F}_4 = \{0, 1, \alpha, 1 + \alpha\}$. -/
noncomputable def f4Gen : GaloisField 2 2 :=
  Classical.choose exists_f4Gen

lemma f4Gen_ne_zero : f4Gen ≠ 0 := (Classical.choose_spec exists_f4Gen).1
lemma f4Gen_ne_one : f4Gen ≠ 1 := (Classical.choose_spec exists_f4Gen).2

private lemma f4_eq_cases (x : GaloisField 2 2) :
    x = 0 ∨ x = 1 ∨ x = f4Gen ∨ x = 1 + f4Gen := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 2)
  have h2 : ∀ y : GaloisField 2 2, y + y = 0 := fun y ↦ by
    have h := (CharP.cast_eq_zero_iff (GaloisField 2 2) 2 2).mpr (dvd_refl 2)
    have h11 : (1 : GaloisField 2 2) + 1 = 0 := by norm_cast at h ⊢
    calc
      y + y = (1 + 1) * y := by ring
      _ = 0 := by rw [h11, zero_mul]
  have hne01 : (0 : GaloisField 2 2) ≠ 1 := zero_ne_one
  have hne0a : (0 : GaloisField 2 2) ≠ f4Gen := f4Gen_ne_zero.symm
  have hne01a : (0 : GaloisField 2 2) ≠ 1 + f4Gen := fun h ↦ f4Gen_ne_one <| by
    have h11 := h2 (1 : GaloisField 2 2)
    calc
      f4Gen = (1 + 1) + f4Gen := by rw [h11, zero_add]
      _ = 1 + (1 + f4Gen) := by ring
      _ = 1 + 0 := by rw [← h]
      _ = 1 := add_zero 1
  have hne1a : (1 : GaloisField 2 2) ≠ f4Gen := f4Gen_ne_one.symm
  have hne11a : (1 : GaloisField 2 2) ≠ 1 + f4Gen := fun h ↦ f4Gen_ne_zero <| by
    have := congrArg (· - 1) h.symm
    simpa using this
  have hnea1a : f4Gen ≠ 1 + f4Gen := fun h ↦ one_ne_zero (α := GaloisField 2 2) <| by
    have := congrArg (· - f4Gen) h.symm
    simp at this
  let S : Finset (GaloisField 2 2) := {0, 1, f4Gen, 1 + f4Gen}
  have hScard : S.card = 4 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem (by simp [hne01, hne0a, hne01a]),
      Finset.card_insert_of_notMem (by simp [hne1a, hne11a]),
      Finset.card_insert_of_notMem (by simp [hnea1a]), Finset.card_singleton]
  have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S <| by
    rw [hScard, ← Nat.card_eq_fintype_card, natCard_f4]
  have hx : x ∈ S := hSuniv ▸ Finset.mem_univ x
  simpa only [S, Finset.mem_insert, Finset.mem_singleton] using hx

/-- Canonical ring embedding $\mathbb{F}_2[\varepsilon]/(\varepsilon^2) \hookrightarrow
\mathbb{F}_4[\varepsilon]/(\varepsilon^2)$. -/
noncomputable def dualZMod2ToF4 : DualNumber (ZMod 2) →+* DualNumber (GaloisField 2 2) where
  toFun x := TrivSqZeroExt.inl (algebraMap (ZMod 2) (GaloisField 2 2) x.fst) +
    TrivSqZeroExt.inr (algebraMap (ZMod 2) (GaloisField 2 2) x.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        add_zero, map_add, map_mul]
  map_zero' := by ext <;> simp
  map_add' x y := by
    ext
    · simp
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        map_add]

private lemma dualZMod2ToF4_fst (x : DualNumber (ZMod 2)) :
    (dualZMod2ToF4 x).fst = algebraMap (ZMod 2) (GaloisField 2 2) x.fst := by
  simp [dualZMod2ToF4]

private lemma dualZMod2ToF4_snd (x : DualNumber (ZMod 2)) :
    (dualZMod2ToF4 x).snd = algebraMap (ZMod 2) (GaloisField 2 2) x.snd := by
  simp only [dualZMod2ToF4, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

/-- Uniform distribution on the 4-element set $\alpha \cdot \mathbb{F}_2[\varepsilon] \subset
\mathbb{F}_4[\varepsilon]/(\varepsilon^2)$. -/
noncomputable def affineSubringCounterexamplePMF : PMF (DualNumber (GaloisField 2 2)) :=
  let _ : Finite (DualNumber (ZMod 2)) := finite_dualNumber_of_finite
  (uniformOfFinite (DualNumber (ZMod 2))).map fun x ↦
    TrivSqZeroExt.inl f4Gen * dualZMod2ToF4 x

private lemma mem_support_affineSubringCounterexamplePMF_iff (r : DualNumber (GaloisField 2 2)) :
    r ∈ affineSubringCounterexamplePMF.support ↔
      ∃ x : DualNumber (ZMod 2), TrivSqZeroExt.inl f4Gen * dualZMod2ToF4 x = r := by
  let _ : Finite (DualNumber (ZMod 2)) := finite_dualNumber_of_finite
  rw [affineSubringCounterexamplePMF, PMF.support_map]
  constructor
  · rintro ⟨x, _, hx⟩; exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_, hx⟩
    rw [PMF.mem_support_iff, uniformOfFinite_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

private lemma isUnit_inl_f4Gen : IsUnit (TrivSqZeroExt.inl f4Gen : DualNumber (GaloisField 2 2)) :=
  ⟨⟨TrivSqZeroExt.inl f4Gen, TrivSqZeroExt.inl f4Gen⁻¹,
    by rw [← TrivSqZeroExt.inl_mul, mul_inv_cancel₀ f4Gen_ne_zero]; rfl,
    by rw [← TrivSqZeroExt.inl_mul, inv_mul_cancel₀ f4Gen_ne_zero]; rfl⟩, rfl⟩

private lemma exists_unit_left_kernel_dualZMod2 {n : ℕ}
    (N : Matrix (Fin (n + 1)) (Fin n) (DualNumber (ZMod 2))) :
    ∃ (w : Fin (n + 1) → DualNumber (ZMod 2)) (i₀ : Fin (n + 1)),
      (w i₀).fst = 1 ∧ ∀ j : Fin n, ∑ i : Fin (n + 1), w i * N i j = 0 := by
  let A : Matrix (Fin n) (Fin (n + 1)) (ZMod 2) := Matrix.of fun j i ↦ (N i j).fst
  let B : Matrix (Fin n) (Fin (n + 1)) (ZMod 2) := Matrix.of fun j i ↦ (N i j).snd
  let K := LinearMap.ker A.mulVecLin
  let I := LinearMap.range A.mulVecLin
  let Q := (Fin n → ZMod 2) ⧸ I
  have hrk := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hq := Submodule.finrank_quotient_add_finrank I
  have hdom : Module.finrank (ZMod 2) (Fin (n + 1) → ZMod 2) = n + 1 := by simp
  have hcod : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
  rw [hdom] at hrk
  rw [hcod] at hq
  have hlt : Module.finrank (ZMod 2) Q < Module.finrank (ZMod 2) K := by
    change Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ I) <
      Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin)
    change Module.finrank (ZMod 2) I + Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) =
      n + 1 at hrk
    omega
  let ψ : K →ₗ[ZMod 2] Q := I.mkQ ∘ₗ B.mulVecLin ∘ₗ K.subtype
  have hnotinj : ¬ Function.Injective ψ := fun hinj ↦
    not_le_of_gt hlt (LinearMap.finrank_le_finrank_of_injective hinj)
  have hne_ker : LinearMap.ker ψ ≠ ⊥ := fun hbot ↦
    hnotinj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_ker
  have hu1_ne : u.1 ≠ 0 := fun h ↦ hu_ne (Subtype.ext h)
  have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (n + 1), u.1 i₀ ≠ 0 := Function.ne_iff.mp hu1_ne
  have hi₀_one : u.1 i₀ = 1 := by
    have hlt2 : (u.1 i₀).val < 2 := ZMod.val_lt _
    have h01 : (u.1 i₀).val = 0 ∨ (u.1 i₀).val = 1 := by omega
    rcases h01 with h0 | h1
    · exact absurd (by simpa [h0] using (ZMod.natCast_zmod_val (u.1 i₀)).symm) hi₀
    · simpa [h1] using (ZMod.natCast_zmod_val (u.1 i₀)).symm
  have hAu : A *ᵥ u.1 = 0 := LinearMap.mem_ker.mp u.2
  have hBu : B *ᵥ u.1 ∈ I := by
    have hmk : I.mkQ (B *ᵥ u.1) = 0 := LinearMap.mem_ker.mp hu_ker
    exact (Submodule.Quotient.mk_eq_zero I).mp hmk
  obtain ⟨v, hv⟩ := hBu
  let w : Fin (n + 1) → DualNumber (ZMod 2) :=
    fun i ↦ TrivSqZeroExt.inl (u.1 i) + TrivSqZeroExt.inr (v i)
  refine ⟨w, i₀, by simp [w, hi₀_one], fun j ↦ ?_⟩
  ext
  · rw [TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_zero]
    have hfst : (∑ i : Fin (n + 1), (w i * N i j).fst) = (A *ᵥ u.1) j := by
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, w, TrivSqZeroExt.fst_mul,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hfst, hAu, Pi.zero_apply]
  · rw [TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_zero]
    have hsnd : (∑ i : Fin (n + 1), (w i * N i j).snd) = (B *ᵥ u.1) j + (A *ᵥ v) j := by
      simp only [DualNumber.snd_mul, w, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, Finset.sum_add_distrib, Matrix.mulVec, dotProduct,
        A, B, Matrix.of_apply]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
    rw [hsnd, show A *ᵥ v = B *ᵥ u.1 from hv, h2]

private lemma uniformOfFinite_map_linearMap_of_surjective {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Finite M] [AddCommGroup N] [Module R N] [Finite N]
    (φ : M →ₗ[R] N) (hφ : Function.Surjective φ) :
    (uniformOfFinite M).map φ = uniformOfFinite N := by
  classical
  cases nonempty_fintype M
  cases nonempty_fintype N
  ext y
  rw [PMF.map_apply, uniformOfFinite_apply, tsum_fintype]
  simp_rw [uniformOfFinite_apply]
  obtain ⟨x₀, rfl⟩ := hφ y
  let eFib : LinearMap.ker φ ≃ {x : M // φ x₀ = φ x} :=
    { toFun := fun k ↦ ⟨x₀ + k.1, by rw [map_add, LinearMap.mem_ker.mp k.2, add_zero]⟩
      invFun := fun x ↦ ⟨x.1 - x₀, by rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact x.2.symm⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  have hcard_f : (Finset.univ.filter fun x : M ↦ φ x₀ = φ x).card =
      Nat.card (LinearMap.ker φ) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_congr eFib]
  have hcard_tot : Nat.card M = Nat.card N * Nat.card (LinearMap.ker φ) := by
    let s : N → M := Function.surjInv hφ
    have hs : ∀ z, φ (s z) = z := Function.surjInv_eq hφ
    let e : M ≃ N × LinearMap.ker φ :=
      { toFun := fun x ↦ (φ x, ⟨x - s (φ x), by rw [LinearMap.mem_ker, map_sub, hs, sub_self]⟩)
        invFun := fun p ↦ s p.1 + p.2.1
        left_inv := fun _ ↦ by simp
        right_inv := fun ⟨z, k⟩ ↦ by
          have hz : φ (s z + k.1) = z := by rw [map_add, hs, LinearMap.mem_ker.mp k.2, add_zero]
          exact Prod.ext hz (Subtype.ext (by simp [hz])) }
    rw [Nat.card_congr e, Nat.card_prod]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_f, hcard_tot, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
      (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm ((Nat.card N : ℝ≥0∞)⁻¹), ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _),
    one_mul]

private lemma pmfTvDist_ge_two_mul_compl_of_support_subset {X : Type*} [Fintype X] [DecidableEq X]
    (P Q : PMF X) (S : Finset X) (hS : ∀ x ∉ S, P.toProbDist x = 0) :
    2 * (∑ x ∈ Sᶜ, Q.toProbDist x) ≤ pmfTvDist P Q := by
  have hPsum : (∑ x ∈ S, P.toProbDist x) = 1 := by
    have h1 : (∑ x : X, P.toProbDist x) = 1 := by
      rw [← signedTotalMass_eq_sum, signedTotalMass_toProbDist]
    rw [← Finset.sum_add_sum_compl S, Finset.sum_eq_zero fun x hx ↦ hS x (Finset.mem_compl.mp hx),
      add_zero] at h1
    exact h1
  have hQsum : (∑ x ∈ S, Q.toProbDist x) + ∑ x ∈ Sᶜ, Q.toProbDist x = 1 := by
    rw [Finset.sum_add_sum_compl, ← signedTotalMass_eq_sum, signedTotalMass_toProbDist]
  rw [pmfTvDist_apply, tsum_fintype, ← Finset.sum_add_sum_compl S]
  have h1 : (∑ x ∈ Sᶜ, Q.toProbDist x) ≤ ∑ x ∈ S, |P.toProbDist x - Q.toProbDist x| := by
    calc
      ∑ x ∈ Sᶜ, Q.toProbDist x = (∑ x ∈ S, P.toProbDist x) - ∑ x ∈ S, Q.toProbDist x := by
            linarith
      _ = ∑ x ∈ S, (P.toProbDist x - Q.toProbDist x) := (Finset.sum_sub_distrib _ _).symm
      _ ≤ |∑ x ∈ S, (P.toProbDist x - Q.toProbDist x)| := le_abs_self _
      _ ≤ ∑ x ∈ S, |P.toProbDist x - Q.toProbDist x| := Finset.abs_sum_le_sum_abs _ _
  have h2 : (∑ x ∈ Sᶜ, |P.toProbDist x - Q.toProbDist x|) = ∑ x ∈ Sᶜ, Q.toProbDist x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [hS x (Finset.mem_compl.mp hx), zero_sub, abs_neg, abs_of_nonneg (Q.toProbDist_nonneg x)]
  linarith

/-- **Source discrepancy counterexample (`Main_File.tex`, lines 188–190, 436–438, 1503–1505)**:
over the non-field finite local ring $R = \mathbb{F}_4[\varepsilon]/(\varepsilon^2)$ (cardinality
$16$), the uniform distribution $\mu$ on $\alpha \cdot \mathbb{F}_2[\varepsilon]$ satisfies both
`NotIdealCosetSupported` and literal `NotSubringCosetSupported`, yet:
1. scaling $\mu$ by the unit $\alpha^{-1}$ destroys `NotSubringCosetSupported` (refuting lines
   1503–1505),
2. `NotAffineSubringSupported` fails for $\mu$, and
3. for every $n \ge 1$ at offset $u = -1$ (matrices of size $n \times (n - 1)$), the
   column-swapping expectation is at least $3/2$, refuting both the qualitative and quantitative
   column-swapping estimates (`thm:qualtheorem`, `thm:quantheorem`) under literal
   `NotSubringCosetSupported`. -/
theorem counterexample_notSubringCosetSupported_insufficient :
    let R := DualNumber (GaloisField 2 2)
    let _ : Finite R := finite_dualNumber_of_finite
    let μ := affineSubringCounterexamplePMF
    IsLocalRing R ∧ ¬ IsField R ∧ Finite R ∧
    NotIdealCosetSupported R μ ∧
    NotSubringCosetSupported R μ ∧
    ¬ NotSubringCosetSupported R (μ.map fun r ↦ TrivSqZeroExt.inl f4Gen⁻¹ * r) ∧
    ¬ NotAffineSubringSupported R μ ∧
    (∀ n : ℕ, (3 / 2 : ℝ) ≤
      ∑' M : Matrix (Fin (n + 1)) (Fin n) R,
        (iidMatrixPMF (n + 1) n μ).toProbDist M *
          pmfTvDist (pmfAddUniformSubmodule (matrixColSpan M) (iidVecPMF (n + 1) μ))
            (pmfAddUniformSubmodule (matrixColSpan M) (uniformOfFinite (Fin (n + 1) → R)))) ∧
    (∀ θ C : ℝ, 0 < θ → θ < 1 → 0 < C →
      ∃ n : ℕ, C * θ ^ (n + 1) <
        ∑' M : Matrix (Fin (n + 1)) (Fin n) R,
          (iidMatrixPMF (n + 1) n μ).toProbDist M *
            pmfTvDist (pmfAddUniformSubmodule (matrixColSpan M) (iidVecPMF (n + 1) μ))
              (pmfAddUniformSubmodule (matrixColSpan M) (uniformOfFinite (Fin (n + 1) → R)))) := by
  classical
  let R := DualNumber (GaloisField 2 2)
  let _ : Finite R := finite_dualNumber_of_finite
  let _ : IsLocalRing R := isLocalRing_dualNumber_of_field
  let _ : Finite (DualNumber (ZMod 2)) := finite_dualNumber_of_finite
  let μ := affineSubringCounterexamplePMF
  have h0_mem : (0 : R) ∈ μ.support :=
    (mem_support_affineSubringCounterexamplePMF_iff 0).mpr ⟨0, by simp⟩
  have h1_mem : TrivSqZeroExt.inl f4Gen ∈ μ.support :=
    (mem_support_affineSubringCounterexamplePMF_iff _).mpr ⟨1, by simp⟩
  have hε_mem : TrivSqZeroExt.inr f4Gen ∈ μ.support :=
    (mem_support_affineSubringCounterexamplePMF_iff _).mpr ⟨DualNumber.eps, by
      ext
      · simp [dualZMod2ToF4_fst]
      · simp [dualZMod2ToF4_fst, dualZMod2ToF4_snd]⟩
  have hNotIdeal : NotIdealCosetSupported R μ :=
    notIdealCosetSupported_iff_exists_isUnit_sub.mpr
      ⟨0, h0_mem, TrivSqZeroExt.inl f4Gen, h1_mem, by rw [sub_zero]; exact isUnit_inl_f4Gen⟩
  have hNotSubring : NotSubringCosetSupported R μ := by
    intro B hB r₀ hsub
    obtain ⟨b₀, hb₀, hb₀_eq⟩ := hsub h0_mem
    have hr₀ : r₀ ∈ B := by
      have : r₀ = -b₀ := eq_neg_of_add_eq_zero_left hb₀_eq
      rw [this]; exact B.neg_mem hb₀
    have hsupp_le : ∀ y ∈ μ.support, y ∈ B := fun y hy ↦ by
      obtain ⟨b, hb, rfl⟩ := hsub hy; exact B.add_mem hr₀ hb
    have hα_mem : TrivSqZeroExt.inl f4Gen ∈ B := hsupp_le _ h1_mem
    have hαε_mem : TrivSqZeroExt.inr f4Gen ∈ B := hsupp_le _ hε_mem
    have hinl_all : ∀ x : GaloisField 2 2, TrivSqZeroExt.inl x ∈ B := fun x ↦ by
      rcases f4_eq_cases x with rfl | rfl | rfl | rfl
      · exact B.zero_mem
      · exact B.one_mem
      · exact hα_mem
      · rw [TrivSqZeroExt.inl_add]; exact B.add_mem B.one_mem hα_mem
    have hεB : DualNumber.eps ∈ B := by
      have hmul := B.mul_mem (hinl_all f4Gen⁻¹) hαε_mem
      have heq : (TrivSqZeroExt.inl f4Gen⁻¹ : R) * TrivSqZeroExt.inr f4Gen = DualNumber.eps := by
        ext
        · simp
        · simp [mul_inv_cancel₀ f4Gen_ne_zero]
      rwa [heq] at hmul
    apply hB
    refine eq_top_iff.mpr fun z _ ↦ ?_
    have hz : (z : DualNumber (GaloisField 2 2)) =
        TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inl z.snd * DualNumber.eps := by
      ext
      · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
          DualNumber.fst_eps, mul_zero, add_zero]
      · rw [TrivSqZeroExt.snd_add, DualNumber.snd_mul, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.fst_inl, DualNumber.fst_eps, DualNumber.snd_eps, mul_one, mul_zero,
          add_zero, zero_add]
    rw [hz]
    exact B.add_mem (hinl_all z.fst) (B.mul_mem (hinl_all z.snd) hεB)
  have hB0_ne_top : dualZMod2ToF4.range ≠ ⊤ := by
    intro htop
    have hmem : TrivSqZeroExt.inl f4Gen ∈ dualZMod2ToF4.range := htop ▸ Subring.mem_top _
    obtain ⟨x, hx⟩ := hmem
    have hfst := congrArg TrivSqZeroExt.fst hx
    rw [dualZMod2ToF4_fst, TrivSqZeroExt.fst_inl] at hfst
    have hlt2 : x.fst.val < 2 := ZMod.val_lt _
    have h01 : x.fst.val = 0 ∨ x.fst.val = 1 := by omega
    rcases h01 with h0 | h1
    · have hx0 : x.fst = 0 := by simpa [h0] using (ZMod.natCast_zmod_val x.fst).symm
      rw [hx0, map_zero] at hfst; exact f4Gen_ne_zero hfst.symm
    · have hx1 : x.fst = 1 := by simpa [h1] using (ZMod.natCast_zmod_val x.fst).symm
      rw [hx1, map_one] at hfst; exact f4Gen_ne_one hfst.symm
  have hNotScaledSubring :
      ¬ NotSubringCosetSupported R (μ.map fun r ↦ TrivSqZeroExt.inl f4Gen⁻¹ * r) := by
    intro h
    refine h dualZMod2ToF4.range hB0_ne_top 0 fun y hy ↦ ?_
    rw [PMF.support_map] at hy
    obtain ⟨r, hr, rfl⟩ := hy
    obtain ⟨x, rfl⟩ := (mem_support_affineSubringCounterexamplePMF_iff r).mp hr
    refine ⟨dualZMod2ToF4 x, ⟨x, rfl⟩, ?_⟩
    dsimp only
    rw [zero_add, ← mul_assoc, ← TrivSqZeroExt.inl_mul, inv_mul_cancel₀ f4Gen_ne_zero]
    simp
  have hNotAffine : ¬ NotAffineSubringSupported R μ := by
    intro h
    refine h dualZMod2ToF4.range hB0_ne_top 0 isUnit_inl_f4Gen.unit fun y hy ↦ ?_
    obtain ⟨x, rfl⟩ := (mem_support_affineSubringCounterexamplePMF_iff y).mp hy
    exact ⟨dualZMod2ToF4 x, ⟨x, rfl⟩, by simp⟩
  have hge : ∀ n : ℕ, (3 / 2 : ℝ) ≤
      ∑' M : Matrix (Fin (n + 1)) (Fin n) R,
        (iidMatrixPMF (n + 1) n μ).toProbDist M *
          pmfTvDist (pmfAddUniformSubmodule (matrixColSpan M) (iidVecPMF (n + 1) μ))
            (pmfAddUniformSubmodule (matrixColSpan M) (uniformOfFinite (Fin (n + 1) → R))) := by
    intro n
    let _ := Fintype.ofFinite R
    let _ := Fintype.ofFinite (DualNumber (ZMod 2))
    let T : Finset R := Finset.univ.image fun x : DualNumber (ZMod 2) ↦
      TrivSqZeroExt.inl f4Gen * dualZMod2ToF4 x
    have hTcard : T.card ≤ 4 := by
      calc
        T.card ≤ (Finset.univ : Finset (DualNumber (ZMod 2))).card := Finset.card_image_le
        _ = Nat.card (DualNumber (ZMod 2)) := (Nat.card_eq_fintype_card).symm
        _ = 4 := by rw [natCard_dualNumber, Nat.card_zmod]
    have hRcard : Nat.card R = 16 := by
      rw [natCard_dualNumber, natCard_f4]
    have hpoint : ∀ M ∈ (iidMatrixPMF (n + 1) n μ).support, (3 / 2 : ℝ) ≤
        pmfTvDist (pmfAddUniformSubmodule (matrixColSpan M) (iidVecPMF (n + 1) μ))
          (pmfAddUniformSubmodule (matrixColSpan M) (uniformOfFinite (Fin (n + 1) → R))) := by
      intro M hM
      have hM_entry : ∀ i j, ∃ x : DualNumber (ZMod 2),
          TrivSqZeroExt.inl f4Gen * dualZMod2ToF4 x = M i j := fun i j ↦ by
        refine (mem_support_affineSubringCounterexamplePMF_iff (M i j)).mp ?_
        rw [PMF.mem_support_iff, iidMatrixPMF_apply] at hM
        rw [PMF.mem_support_iff]
        intro h0
        apply hM
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        exact Finset.prod_eq_zero (Finset.mem_univ j) h0
      choose N hN using hM_entry
      obtain ⟨w, i₀, hi₀, hwN⟩ := exists_unit_left_kernel_dualZMod2 (Matrix.of N)
      let φ : (Fin (n + 1) → R) →ₗ[R] R :=
        { toFun := fun x ↦ ∑ i : Fin (n + 1), dualZMod2ToF4 (w i) * x i
          map_add' := fun x y ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c x ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      have hker : ∀ b ∈ matrixColSpan M, φ b = 0 := by
        intro b hb
        obtain ⟨c, rfl⟩ := (mem_matrixColSpan_iff M b).mp hb
        change ∑ i : Fin (n + 1), dualZMod2ToF4 (w i) * (∑ j : Fin n, M i j * c j) = 0
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        calc
          ∑ i : Fin (n + 1), dualZMod2ToF4 (w i) * (M i j * c j)
              = (TrivSqZeroExt.inl f4Gen * c j) *
                  dualZMod2ToF4 (∑ i : Fin (n + 1), w i * N i j) := by
                rw [map_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [← hN i j, map_mul]; ring
          _ = 0 := by
                have hj := hwN j
                change (∑ i : Fin (n + 1), w i * N i j) = 0 at hj
                rw [hj, map_zero, mul_zero]
      have hunit_i₀ : IsUnit (dualZMod2ToF4 (w i₀)) := by
        have hfst : (dualZMod2ToF4 (w i₀)).fst = 1 := by rw [dualZMod2ToF4_fst, hi₀, map_one]
        refine ⟨⟨dualZMod2ToF4 (w i₀),
          TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-(dualZMod2ToF4 (w i₀)).snd), ?_, ?_⟩, rfl⟩
        · ext
          · simp [hfst]
          · simp [hfst]
        · ext
          · simp [hfst]
          · simp [hfst]
      have hsurj : Function.Surjective φ := fun r ↦ by
        refine ⟨Pi.single (M := fun _ ↦ R) i₀ (((hunit_i₀.unit⁻¹ : Rˣ) : R) * r), ?_⟩
        change ∑ i : Fin (n + 1), dualZMod2ToF4 (w i) *
          Pi.single (M := fun _ ↦ R) i₀ (((hunit_i₀.unit⁻¹ : Rˣ) : R) * r) i = r
        rw [Finset.sum_eq_single i₀]
        · simp only [Pi.single_eq_same, ← mul_assoc]
          have : dualZMod2ToF4 (w i₀) * ((hunit_i₀.unit⁻¹ : Rˣ) : R) = 1 := hunit_i₀.unit.mul_inv
          rw [this, one_mul]
        · intro i _ hi; simp [Pi.single_eq_of_ne hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hadd_map (V : PMF (Fin (n + 1) → R)) :
          (pmfAddUniformSubmodule (matrixColSpan M) V).map φ = V.map φ := by
        rw [pmfAddUniformSubmodule_def, PMF.map_bind, ← PMF.bind_pure_comp φ V]
        refine congr_arg V.bind (funext fun v ↦ ?_)
        rw [PMF.map_comp]
        have hconst : (φ ∘ fun b : matrixColSpan M ↦ v + b.1) = fun _ ↦ φ v := funext fun b ↦ by
          simp [map_add, hker b.1 b.2]
        rw [hconst]
        ext z
        change ((uniformOfFinite (matrixColSpan M)).map fun _ ↦ φ v) z = PMF.pure (φ v) z
        rw [PMF.map_apply, PMF.pure_apply]
        by_cases hz : z = φ v
        · simp only [hz, ↓reduceIte, (uniformOfFinite (matrixColSpan M)).tsum_coe]
        · simp [hz]
      have hdp := pmfTvDist_map_le φ
        (pmfAddUniformSubmodule (matrixColSpan M) (iidVecPMF (n + 1) μ))
        (pmfAddUniformSubmodule (matrixColSpan M) (uniformOfFinite (Fin (n + 1) → R)))
      rw [hadd_map, hadd_map, uniformOfFinite_map_linearMap_of_surjective φ hsurj] at hdp
      refine le_trans ?_ hdp
      have hsupp_T : ∀ r ∉ T, ((iidVecPMF (n + 1) μ).map φ).toProbDist r = 0 := fun r hr ↦ by
        rw [PMF.toProbDist_apply]
        suffices h0 : ((iidVecPMF (n + 1) μ).map φ) r = 0 by simp [h0]
        by_contra hne
        have hmem : r ∈ ((iidVecPMF (n + 1) μ).map φ).support := (PMF.mem_support_iff _ _).mpr hne
        rw [PMF.support_map] at hmem
        obtain ⟨v, hv, rfl⟩ := hmem
        have hv_entry : ∀ i, ∃ y : DualNumber (ZMod 2),
            TrivSqZeroExt.inl f4Gen * dualZMod2ToF4 y = v i := fun i ↦
          (mem_support_affineSubringCounterexamplePMF_iff (v i)).mp
            ((mem_support_iidVecPMF (n + 1) μ v).mp hv i)
        choose y hy using hv_entry
        apply hr
        refine Finset.mem_image.mpr ⟨∑ i : Fin (n + 1), w i * y i, Finset.mem_univ _, ?_⟩
        change TrivSqZeroExt.inl f4Gen * dualZMod2ToF4 (∑ i : Fin (n + 1), w i * y i) =
          ∑ i : Fin (n + 1), dualZMod2ToF4 (w i) * v i
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hy i, map_mul]; ring
      have hlb := pmfTvDist_ge_two_mul_compl_of_support_subset
        ((iidVecPMF (n + 1) μ).map φ) (uniformOfFinite R) T hsupp_T
      refine le_trans ?_ hlb
      have hcompl_card : (12 : ℕ) ≤ Tᶜ.card := by
        have htot : T.card + Tᶜ.card = 16 := by
          rw [Finset.card_add_card_compl, ← Nat.card_eq_fintype_card, hRcard]
        omega
      have hsum_unif : (∑ r ∈ Tᶜ, (uniformOfFinite R).toProbDist r) =
          (Tᶜ.card : ℝ) * (16 : ℝ)⁻¹ := by
        simp_rw [toProbDist_uniformOfFinite, hRcard, Finset.sum_const, nsmul_eq_mul]
        norm_num
      rw [hsum_unif]
      have h12 : (12 : ℝ) ≤ (Tᶜ.card : ℝ) := by exact_mod_cast hcompl_card
      linarith
    rw [tsum_fintype]
    calc
      (3 / 2 : ℝ) = (∑ M : Matrix (Fin (n + 1)) (Fin n) R,
            (iidMatrixPMF (n + 1) n μ).toProbDist M) * (3 / 2 : ℝ) := by
          rw [← signedTotalMass_eq_sum, signedTotalMass_toProbDist, one_mul]
      _ = ∑ M : Matrix (Fin (n + 1)) (Fin n) R,
            (iidMatrixPMF (n + 1) n μ).toProbDist M * (3 / 2 : ℝ) := Finset.sum_mul _ _ _
      _ ≤ ∑ M : Matrix (Fin (n + 1)) (Fin n) R,
            (iidMatrixPMF (n + 1) n μ).toProbDist M *
              pmfTvDist (pmfAddUniformSubmodule (matrixColSpan M) (iidVecPMF (n + 1) μ))
                (pmfAddUniformSubmodule (matrixColSpan M) (uniformOfFinite (Fin (n + 1) → R))) := by
          refine Finset.sum_le_sum fun M _ ↦ ?_
          by_cases hM : M ∈ (iidMatrixPMF (n + 1) n μ).support
          · exact mul_le_mul_of_nonneg_left (hpoint M hM) (PMF.toProbDist_nonneg _ M)
          · have h0 : (iidMatrixPMF (n + 1) n μ).toProbDist M = 0 := by
              rw [PMF.mem_support_iff, not_not] at hM
              rw [PMF.toProbDist_apply, hM, ENNReal.toReal_zero]
            rw [h0, zero_mul, zero_mul]
  refine ⟨isLocalRing_dualNumber_of_field, DualNumber.not_isField, finite_dualNumber_of_finite,
    hNotIdeal, hNotSubring, hNotScaledSubring, hNotAffine, hge, fun θ C hθ_pos hθ_lt hC_pos ↦ ?_⟩
  have htend : Filter.Tendsto (fun n : ℕ ↦ θ ^ (n + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt).comp (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (C⁻¹) (inv_pos.mpr hC_pos)
  have hθN : θ ^ (N + 1) < C⁻¹ := by
    have h := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hθ_pos _)] at h
  have hlt : C * θ ^ (N + 1) < 3 / 2 := by
    have := mul_lt_mul_of_pos_left hθN hC_pos
    rw [mul_inv_cancel₀ hC_pos.ne'] at this
    linarith
  exact ⟨N, hlt.trans_le (hge N)⟩

end SubringCosetCounterexample

/-! ### 2. Intended-domain joint non-vacuity witness on $\mathbb{Z}/4\mathbb{Z}$ -/

section NonVacuityWitness

local instance instIsLocalRingZMod4 : IsLocalRing (ZMod 4) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  inferInstanceAs (IsLocalRing (ZMod (2 ^ 2)))

private lemma not_isUnit_two_zmod4 : ¬ IsUnit (2 : ZMod 4) := by
  rintro ⟨u, hu⟩
  have h1 : (2 : ZMod 4) * (u⁻¹ : (ZMod 4)ˣ) = 1 := by rw [← hu]; exact u.mul_inv
  have h2 : (2 : ZMod 4) * (2 * (u⁻¹ : (ZMod 4)ˣ)) = 2 * 1 := congrArg (2 * ·) h1
  have h4 : (2 : ZMod 4) * 2 = 0 := by decide
  rw [← mul_assoc, h4, zero_mul, mul_one] at h2
  exact absurd h2 (by decide)

/-- Symmetric Bernoulli distribution on $\mathbb{Z}/4\mathbb{Z}$, assigning probability $1/2$ to $0$
and $1/2$ to $1$ (and $0$ to $2, 3$). -/
noncomputable def bernoulliZMod4 : PMF (ZMod 4) :=
  PMF.ofFintype (fun x : ZMod 4 ↦ if x = 0 ∨ x = 1 then (1 / 2 : ℝ≥0∞) else 0) (by
    have hsum : (∑ x : ZMod 4, if x = 0 ∨ x = 1 then (1 / 2 : ℝ≥0∞) else 0) =
        (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) + 0 + 0 := by
      have h4 : (∑ x : ZMod 4, if x = 0 ∨ x = 1 then (1 / 2 : ℝ≥0∞) else 0) =
          (if (0 : ZMod 4) = 0 ∨ (0 : ZMod 4) = 1 then (1 / 2 : ℝ≥0∞) else 0) +
          (if (1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 1 then (1 / 2 : ℝ≥0∞) else 0) +
          (if (2 : ZMod 4) = 0 ∨ (2 : ZMod 4) = 1 then (1 / 2 : ℝ≥0∞) else 0) +
          (if (3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 1 then (1 / 2 : ℝ≥0∞) else 0) :=
        Fin.sum_univ_four fun x : ZMod 4 ↦ if x = 0 ∨ x = 1 then (1 / 2 : ℝ≥0∞) else 0
      rw [h4]
      have h2 : ¬ ((2 : ZMod 4) = 0 ∨ (2 : ZMod 4) = 1) := by decide
      have h3 : ¬ ((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 1) := by decide
      simp [h2, h3]
    rw [hsum, add_zero, add_zero, ENNReal.add_halves])

private lemma bernoulliZMod4_apply_val :
    bernoulliZMod4.toProbDist 0 = 1 / 2 ∧
    bernoulliZMod4.toProbDist 1 = 1 / 2 ∧
    bernoulliZMod4.toProbDist 2 = 0 ∧
    bernoulliZMod4.toProbDist 3 = 0 := by
  have h2 : ¬ ((2 : ZMod 4) = 0 ∨ (2 : ZMod 4) = 1) := by decide
  have h3 : ¬ ((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 1) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [PMF.toProbDist_apply, bernoulliZMod4, PMF.ofFintype_apply]; simp
  · rw [PMF.toProbDist_apply, bernoulliZMod4, PMF.ofFintype_apply]; simp
  · rw [PMF.toProbDist_apply, bernoulliZMod4, PMF.ofFintype_apply]; simp [h2]
  · rw [PMF.toProbDist_apply, bernoulliZMod4, PMF.ofFintype_apply]; simp [h3]

private lemma zmod4_residue_two_eq_zero :
    IsLocalRing.residue (ZMod 4) 2 = 0 := by
  have h2_mem : (2 : ZMod 4) ∈ IsLocalRing.maximalIdeal (ZMod 4) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact not_isUnit_two_zmod4
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr h2_mem

private lemma zmod4_residueField_cases
    (y : IsLocalRing.ResidueField (ZMod 4)) : y = 0 ∨ y = 1 := by
  have hπ2 : IsLocalRing.residue (ZMod 4) 2 = 0 := zmod4_residue_two_eq_zero
  have hπ3 : IsLocalRing.residue (ZMod 4) 3 = 1 := by
    have h3 : (3 : ZMod 4) = 1 + 2 := by decide
    rw [h3, map_add, map_one, hπ2, add_zero]
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  fin_cases x
  · left; exact map_zero _
  · right; exact map_one _
  · left; exact hπ2
  · right; exact hπ3

/-- **Intended-domain joint non-vacuity witness**: on the non-field finite local ring
$\mathbb{Z}/4\mathbb{Z}$ with non-uniform Bernoulli($1/2$) distribution `bernoulliZMod4`, all
hypotheses of the main universality theorem and its corollaries hold simultaneously with
$\mathrm{maxL2LinfBound}(\mathbb{Z}/4\mathbb{Z}, \mu) = \sqrt{2}/2 < 3/4 < 1$, yielding explicit
exponential convergence $O((3/4)^n)$ for Parts (A)–(C) and Corollaries 1–2. -/
theorem nonvacuity_witness_zmod4_bernoulli :
    let μ := bernoulliZMod4
    IsLocalRing (ZMod 4) ∧
    ¬ IsField (ZMod 4) ∧
    Finite (ZMod 4) ∧
    μ ≠ uniformOfFinite (ZMod 4) ∧
    NotIdealCosetSupported (ZMod 4) μ ∧
    NotAffineSubringSupported (ZMod 4) μ ∧
    maxL2LinfBound (ZMod 4) μ = Real.sqrt 2 / 2 ∧
    maxL2LinfBound (ZMod 4) μ < 3 / 4 ∧
    (∀ u : ℤ, ∃ C > 0, ∀ n : ℕ,
      pmfTvDist ((iidMatrixPMF n (Int.toNat ((n : ℤ) + u)) μ).map matrixCokerClass)
        ((haarMatrixPMF (ZMod 4) n (Int.toNat ((n : ℤ) + u))).map matrixCokerClass) ≤
        C * (3 / 4 : ℝ) ^ n) ∧
    (∃ C > 0, ∀ n : ℕ,
      pmfTvDist ((iidMatrixPMF n n μ).map fun M ↦ (matrixCokerClass M, M.det))
        ((haarMatrixPMF (ZMod 4) n n).map fun M ↦ (matrixCokerClass M, M.det)) ≤
        C * (3 / 4 : ℝ) ^ n) ∧
    (∀ u : ℤ, ∃ C > 0, ∀ n : ℕ,
      pmfTvDist ((iidMatrixPMF n (Int.toNat ((n : ℤ) + u)) μ).map matrixColSpan)
        ((haarMatrixPMF (ZMod 4) n (Int.toNat ((n : ℤ) + u))).map matrixColSpan) ≤
        C * (3 / 4 : ℝ) ^ n) ∧
    (∃ C > 0, ∀ n : ℕ,
      pmfTvDist ((iidMatrixPMF n n μ).map fun M ↦ (matrixColSpan M, M.det))
        ((haarMatrixPMF (ZMod 4) n n).map fun M ↦ (matrixColSpan M, M.det)) ≤
        C * (3 / 4 : ℝ) ^ n) ∧
    (∀ (A : Type u) [AddCommGroup A] [Module (ZMod 4) A] [Finite A] (u : ℤ),
      let _ : Module.Finite (ZMod 4) A := .of_finite
      Filter.Tendsto (fun n : ℕ ↦
        ((iidMatrixPMF n (Int.toNat ((n : ℤ) + u)) μ).map matrixCokerClass).toProbDist
          (FinModIsoClass.of (ZMod 4) A))
        Filter.atTop (nhds (sawinWoodWeight (ZMod 4) A u))) ∧
    (∃ C > 0, ∀ n : ℕ,
      pmfTvDist ((iidMatrixPMF n n μ).map Matrix.det)
        ((haarMatrixPMF (ZMod 4) n n).map Matrix.det) ≤ C * (3 / 4 : ℝ) ^ n) := by
  classical
  let μ := bernoulliZMod4
  obtain ⟨hb0, hb1, hb2, hb3⟩ := bernoulliZMod4_apply_val
  have hnotField : ¬ IsField (ZMod 4) := fun hf ↦ by
    obtain ⟨y, hy⟩ := hf.mul_inv_cancel (show (2 : ZMod 4) ≠ 0 by decide)
    have h2 : (2 : ZMod 4) * (2 * y) = 2 * 1 := congrArg (2 * ·) hy
    have h4 : (2 : ZMod 4) * 2 = 0 := by decide
    rw [← mul_assoc, h4, zero_mul, mul_one] at h2
    exact absurd h2 (by decide)
  have hne_unif : μ ≠ uniformOfFinite (ZMod 4) := fun h ↦ by
    have h2eq : μ.toProbDist 2 = (uniformOfFinite (ZMod 4)).toProbDist 2 :=
      congrArg (·.toProbDist 2) h
    rw [hb2, PMF.toProbDist_apply, uniformOfFinite_apply, Nat.card_zmod] at h2eq
    norm_num at h2eq
  have hI : NotIdealCosetSupported (ZMod 4) μ := by
    refine notIdealCosetSupported_iff_exists_isUnit_sub.mpr ⟨0, ?_, 1, ?_, by simp⟩
    · rw [PMF.mem_support_iff]; intro h0
      have : μ.toProbDist 0 = 0 := by rw [PMF.toProbDist_apply, h0, ENNReal.toReal_zero]
      linarith [hb0]
    · rw [PMF.mem_support_iff]; intro h0
      have : μ.toProbDist 1 = 0 := by rw [PMF.toProbDist_apply, h0, ENNReal.toReal_zero]
      linarith [hb1]
  have hB : NotAffineSubringSupported (ZMod 4) μ := notAffineSubringSupported_zmod 4 μ
  let k := IsLocalRing.ResidueField (ZMod 4)
  have hk_fin : Finite k := Finite.of_surjective _ IsLocalRing.residue_surjective
  let _ := Fintype.ofFinite k
  have hk_cases : ∀ y : k, y = 0 ∨ y = 1 := zmod4_residueField_cases
  have hres_prob : ∀ y : k, (residueModPMF (ZMod 4) μ).toProbDist y = 1 / 2 := fun y ↦ by
    rw [residueModPMF_def, toProbDist_map, signedPushforward_apply, tsum_fintype]
    have hsub : (∑ x : {x : ZMod 4 // IsLocalRing.residue (ZMod 4) x = y}, μ.toProbDist x.1) =
        ∑ x : ZMod 4, if IsLocalRing.residue (ZMod 4) x = y then μ.toProbDist x else 0 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (Finset.univ.filter fun x : ZMod 4 ↦
        IsLocalRing.residue (ZMod 4) x = y) (by simp) fun x ↦ μ.toProbDist x).symm
    have h4 : (∑ x : ZMod 4, if IsLocalRing.residue (ZMod 4) x = y then μ.toProbDist x else 0) =
        (if IsLocalRing.residue (ZMod 4) 0 = y then μ.toProbDist 0 else 0) +
        (if IsLocalRing.residue (ZMod 4) 1 = y then μ.toProbDist 1 else 0) +
        (if IsLocalRing.residue (ZMod 4) 2 = y then μ.toProbDist 2 else 0) +
        (if IsLocalRing.residue (ZMod 4) 3 = y then μ.toProbDist 3 else 0) :=
      Fin.sum_univ_four fun x : ZMod 4 ↦
        if IsLocalRing.residue (ZMod 4) x = y then μ.toProbDist x else 0
    rw [hsub, h4, map_zero, map_one, hb0, hb1, hb2, hb3, ite_self, ite_self, add_zero, add_zero]
    rcases hk_cases y with rfl | rfl
    · simp [one_ne_zero (α := k)]
    · simp [zero_ne_one (α := k)]
  have hlinf : pmfLinfNorm (residueModPMF (ZMod 4) μ) = 1 / 2 := by
    apply le_antisymm
    · rw [pmfLinfNorm_def]
      refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
      rintro _ ⟨y, rfl⟩
      rw [hres_prob y]
    · rw [← hres_prob 0]; exact le_pmfLinfNorm _ 0
  have hchar : ringChar k = 2 := by
    have h2 : (2 : k) = 0 := by
      have h0 : IsLocalRing.residue (ZMod 4) 2 = 0 := zmod4_residue_two_eq_zero
      rw [← map_ofNat (IsLocalRing.residue (ZMod 4)) 2]
      exact h0
    have hprime : (ringChar k).Prime := CharP.prime_ringChar k
    have hdvd : ringChar k ∣ 2 := (ringChar.spec k 2).mp (by exact_mod_cast h2)
    exact (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hprime.ne_one
  have hmaxEntry : maxEntryBound (ZMod 4) μ = 1 / 2 := by
    rw [maxEntryBound_def, hlinf, hchar]; norm_num
  have hkuniv : (Finset.univ : Finset k) = {0, 1} := by
    ext y; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hk_cases y
  have hl2 : signedL2Norm (residueModPMF (ZMod 4) μ).toProbDist = Real.sqrt 2 / 2 := by
    rw [signedL2Norm_def, tsum_fintype, hkuniv,
      Finset.sum_pair (zero_ne_one (α := k)), hres_prob 0, hres_prob 1]
    have h12 : (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 / 2 := by norm_num
    rw [h12, Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity), div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hbound : maxL2LinfBound (ZMod 4) μ = Real.sqrt 2 / 2 := by
    rw [maxL2LinfBound_def, hl2, hmaxEntry]
    refine max_eq_left ?_
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hlt34 : maxL2LinfBound (ZMod 4) μ < 3 / 4 := by
    rw [hbound]
    have hsq : (Real.sqrt 2 / 2) ^ 2 < (3 / 4 : ℝ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  exact ⟨inferInstance, hnotField, inferInstance, hne_unif, hI, hB, hbound, hlt34,
    fun u ↦ pmfTvDist_matrixCokerClass_le hI hB u hlt34,
    pmfTvDist_matrixCokerClass_det_le hI hB hlt34,
    fun u ↦ pmfTvDist_matrixColSpan_le hI hB u hlt34,
    pmfTvDist_matrixColSpan_det_le hI hB hlt34,
    fun A _ _ _ u ↦ tendsto_iidMatrix_coker_prob A hI hB u,
    pmfTvDist_det_le hI hB hlt34⟩

end NonVacuityWitness

end Papers.arxiv_2601_10821
