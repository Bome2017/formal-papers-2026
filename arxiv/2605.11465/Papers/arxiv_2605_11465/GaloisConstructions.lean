module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hengfeng Liu, Sihem Mesnager, Chunming
   Tang, Xuemin Zheng, "Beyond Polynomials: Optimal Locally Recoverable Codes from Good Rational
   Functions", arXiv:2605.11465 (v2), https://arxiv.org/abs/2605.11465. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2605_11465.EvalP1
public import Papers.arxiv_2605_11465.GaloisCharacterization
public import Papers.arxiv_2605_11465.GaloisTrace
public import Papers.arxiv_2605_11465.GoodRationalLRC

import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Explicit Galois Constructions of Good Rational Functions and Comparison

This module formalizes the explicit Galois constructions (`r = 2` and `r = 3`) and Tamo--Barg
polynomial comparisons in Section 5.2 (`Constructions and comparisons`) of `arXiv:2605.11465v2`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `r = 2` cubic Galois construction (`gal1RatFunc`, `gal1RatFunc_mod_three_eq_{zero,one,two}`,
  `proposition_gal1`),
- `r = 3` quartic Galois construction (`gal2RatFunc`, `gal2RatFunc_mod_four_eq_{three,one}`,
  `proposition_gal2`),
- Sharpness, non-polynomiality, full `(q + 1)`-length optimal LRC families, and finite-field
  witnesses (`ncard_tSplitOne_gal{1,2}RatFunc_eq_floor_div`, `optimal_lrc_family_gal{1,2}`,
  `witness_gal1_zmod_five`, `witness_gal2_zmod_seven`),
- Comparison with good polynomials (`ncard_tSplitOne_polynomial_le_div`,
  `polynomial_isGoodRational_length_le_card`, `gal{1,2}RatFunc_strictly_beats_polynomial`).

## Source correspondence

* `maina.tex`, `arXiv:2605.11465v2`, lines 1380–1461:
  - Explicit `r = 2` cubic Galois construction and comparison (`maina.tex:1384-1415`)
  - Explicit `r = 3` quartic Galois construction and comparison (`maina.tex:1418-1457`)
-/

public section

namespace Papers.arxiv_2605_11465

open scoped IntermediateField Polynomial

section SharedHelpers

variable {K : Type*} [Field K]

private lemma X_sub_C_ne_zero (c : K) : (RatFunc.X - RatFunc.C c : RatFunc K) ≠ 0 := by
  simpa [sub_eq_add_neg, map_neg] using
    RatFunc.C_mul_X_add_C_ne_zero (K := K) (c := 1) (d := -c) (Or.inl one_ne_zero)

private lemma C_ne_zero_of {c : K} (hc : c ≠ 0) : (RatFunc.C c : RatFunc K) ≠ 0 := fun h0 ↦
  hc (RatFunc.C_injective (by simpa using h0))

private lemma mobiusOf_mul_left {k : K} (hk : k ≠ 0) (a b c d : K) :
    RatFunc.mobiusOf (k * a) (k * b) (k * c) (k * d) = RatFunc.mobiusOf a b c d := by
  rw [RatFunc.mobiusOf_def, RatFunc.mobiusOf_def]
  conv_rhs => rw [← mul_div_mul_left _ _ (C_ne_zero_of hk)]
  congr 1 <;> simp only [map_mul] <;> ring

private lemma isCoprime_sub_C_of_eval_ne_zero {f : K[X]} {c : K} (hc : f.eval c ≠ 0) :
    IsCoprime f (Polynomial.X - Polynomial.C c) :=
  ((Polynomial.irreducible_X_sub_C c).coprime_iff_not_dvd.mpr fun hdvd ↦
    hc (Polynomial.dvd_iff_isRoot.mp hdvd)).symm

private lemma ratEval_mobiusOf_eq_self_iff [DecidableEq K] {a b c d : K}
    (hdet : a * d - b * c ≠ 0) (hc : c ≠ 0) (e : Option K) :
    ratEval (RatFunc.mobiusOf a b c d) e = e ↔
      ∃ x : K, e = some x ∧ c * x ^ 2 + (d - a) * x - b = 0 := by
  rw [RatFunc.mobiusOf_def]
  let f : K[X] := Polynomial.C a * Polynomial.X + Polynomial.C b
  let g : K[X] := Polynomial.C c * Polynomial.X + Polynomial.C d
  let k := (a * d - b * c)⁻¹
  have hcop : IsCoprime f g := ⟨Polynomial.C (-c * k), Polynomial.C (a * k), by
    rw [show Polynomial.C (-c * k) * f + Polynomial.C (a * k) * g =
      Polynomial.C ((a * d - b * c) * k) by simp [f, g]; ring, mul_inv_cancel₀ hdet, map_one]⟩
  have hg_ne : g ≠ 0 := fun h0 ↦ hc <| by simpa [g] using congrArg (fun p : K[X] ↦ p.coeff 1) h0
  rw [show (RatFunc.C a * RatFunc.X + RatFunc.C b) / (RatFunc.C c * RatFunc.X + RatFunc.C d) =
      algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g by
    simp [f, g, RatFunc.algebraMap_C, RatFunc.algebraMap_X]]
  cases e with
  | none =>
      rw [ratEval_of_div_none hcop hg_ne]
      have hdf : f.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_C_mul_le a _).trans (by simp)) (by simp))
      have hdg : g.natDegree = 1 := le_antisymm ((Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_C_mul_le c _).trans (by simp)) (by simp)))
        (Polynomial.le_natDegree_of_ne_zero (by simp [g, hc]))
      simp only [show ¬ g.natDegree < f.natDegree by omega, ↓reduceIte]; split_ifs <;> simp
  | some x =>
      rw [ratEval_of_div_some hcop hg_ne x]; simp only [f, g, Polynomial.eval_C,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
      refine ⟨fun h ↦ ?_, fun ⟨y, hy, hy0⟩ ↦ ?_⟩
      · by_cases hden : c * x + d = 0
        · simp [hden] at h
        · simp only [hden, ↓reduceIte, Option.some.injEq] at h
          exact ⟨x, rfl, by rw [div_eq_iff hden] at h; linear_combination -h⟩
      · obtain rfl : x = y := Option.some.inj hy
        have hden : c * x + d ≠ 0 := fun h0 ↦
          hdet (by linear_combination a * h0 - c * (x * h0 - hy0))
        simp only [hden, ↓reduceIte, Option.some.injEq]
        exact (div_eq_iff hden).mpr (by linear_combination -hy0)

private lemma galoisTrace_spec_triple {φ : RatFunc K ≃ₐ[K] RatFunc K} {r : ℕ}
    (hr : 1 ≤ r) (hord : orderOf φ = r + 1)
    (hnonaff : ∀ u v : K, φ RatFunc.X ≠ RatFunc.C u * RatFunc.X + RatFunc.C v)
    {h : RatFunc K} (heq : h = galoisTraceRatFunc φ r) :
    ratDeg h = r + 1 ∧ IsGalois K⟮h⟯ (RatFunc K) ∧
      Nat.card (RatFunc K ≃ₐ[K⟮h⟯] RatFunc K) = r + 1 :=
  heq ▸ ⟨ratDeg_galoisTraceRatFunc hr hord hnonaff, isGalois_galoisTraceRatFunc hr hord hnonaff,
    card_algEquiv_galoisTraceRatFunc hr hord hnonaff⟩

private lemma galoisTrace_orbit_facts [Fintype K] [DecidableEq K]
    {φ : RatFunc K ≃ₐ[K] RatFunc K} {r : ℕ} (hr : 1 ≤ r) (hord : orderOf φ = r + 1)
    (hnonaff : ∀ u v : K, φ RatFunc.X ≠ RatFunc.C u * RatFunc.X + RatFunc.C v) :
    (∀ a : Option K, ratEval (φ RatFunc.X) a ∈ placeOrbitFin (galoisTraceRatFunc φ r) a) ∧
      (∀ {a : Option K}, ratEval (φ RatFunc.X) a = a →
        placeOrbitFin (galoisTraceRatFunc φ r) a = {a}) := by
  have := isGalois_galoisTraceRatFunc hr hord hnonaff
  let eGal := zpowersEquivAlgEquivGaloisTrace hr hord hnonaff
  let φGal := eGal ⟨φ, Subgroup.mem_zpowers _⟩
  have hφGal_restrict : φGal.restrictScalars K = φ := RatFunc.algEquiv_ext (by
    change φGal RatFunc.X = φ RatFunc.X; rw [coe_zpowersEquivAlgEquivGaloisTrace_apply])
  have hφGal_symm : φGal.symm.restrictScalars K = φ.symm := RatFunc.algEquiv_ext <|
    φ.injective <| by
      rw [AlgEquiv.apply_symm_apply]
      exact (congrArg (· (φGal.symm RatFunc.X)) hφGal_restrict).symm.trans
        (φGal.apply_symm_apply _)
  have hstep : ∀ x : Option K, φGal.symm • placeP1 K x = placeP1 K (ratEval (φ RatFunc.X) x) :=
    fun x ↦ by
      rw [← TauCeti.Place.restrictScalars_smul (F := K), hφGal_symm,
        smul_placeP1_eq_placeP1_ratEval]
  refine ⟨fun x ↦ by rw [mem_placeOrbitFin_iff]; exact ⟨φGal.symm, hstep x⟩, fun {a} ha ↦ ?_⟩
  have hsmul_inv : φGal.symm • placeP1 K a = placeP1 K a := (hstep a).trans (congrArg _ ha)
  have hsmul : φGal • placeP1 K a = placeP1 K a :=
    (inv_smul_eq_iff.mp (show φGal⁻¹ • placeP1 K a = placeP1 K a from hsmul_inv)).symm
  have hpow_smul : ∀ n : ℤ, (φGal ^ n) • placeP1 K a = placeP1 K a := fun n ↦ by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih => rw [zpow_add_one, mul_smul, hsmul, ih]
    | pred k ih =>
        rw [zpow_sub_one, mul_smul, show φGal⁻¹ • placeP1 K a = placeP1 K a from hsmul_inv, ih]
  ext b; rw [mem_placeOrbitFin_iff, Finset.mem_singleton]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun hba ↦ hba ▸ ⟨1, one_smul _ _⟩⟩
  obtain ⟨g, rfl⟩ := eGal.surjective σ; obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp g.2
  rw [show eGal g = φGal ^ n by rw [← map_zpow]; exact congrArg eGal (Subtype.ext hn.symm),
    hpow_smul] at hσ
  exact (placeP1_injective K hσ).symm

private lemma mem_shortOrbitsFin_galoisTrace_iff [Fintype K] [DecidableEq K]
    {φ : RatFunc K ≃ₐ[K] RatFunc K} {r : ℕ} (hr : 1 ≤ r) (hord : orderOf φ = r + 1)
    (hnonaff : ∀ u v : K, φ RatFunc.X ≠ RatFunc.C u * RatFunc.X + RatFunc.C v) (P : K → Prop)
    (hfix : ∀ a : Option K, ratEval (φ RatFunc.X) a = a ↔ ∃ x : K, a = some x ∧ P x)
    (hcard1 : ∀ O ∈ shortOrbitsFin (galoisTraceRatFunc φ r), O.card = 1)
    (O : Finset (Option K)) :
    O ∈ shortOrbitsFin (galoisTraceRatFunc φ r) ↔ ∃ x : K, P x ∧ O = {some x} := by
  have := isGalois_galoisTraceRatFunc hr hord hnonaff
  have hdeg := ratDeg_galoisTraceRatFunc hr hord hnonaff
  obtain ⟨hmem_orb, hfix_orb⟩ := galoisTrace_orbit_facts hr hord hnonaff
  refine ⟨fun hO ↦ ?_, fun ⟨x, hx, heq⟩ ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := mem_orbitsFin_iff.mp (mem_shortOrbitsFin_iff.mp hO).1
    have hsingle : placeOrbitFin (galoisTraceRatFunc φ r) a = {a} :=
      (Finset.card_eq_one.mp (hcard1 _ hO)).elim fun _ hx ↦ by
        have ha := mem_placeOrbitFin_self (galoisTraceRatFunc φ r) a
        rw [hx, Finset.mem_singleton] at ha; rwa [← ha] at hx
    obtain ⟨x, rfl, hx⟩ := (hfix a).mp
      (by have hm := hmem_orb a; rwa [hsingle, Finset.mem_singleton] at hm)
    exact ⟨x, hx, hsingle⟩
  · subst heq; rw [mem_shortOrbitsFin_iff, mem_orbitsFin_iff, hdeg]
    exact ⟨⟨some x, hfix_orb ((hfix (some x)).mpr ⟨x, rfl, hx⟩)⟩, by simp; omega⟩

private lemma card_shortOrbitsFin_eq_card_roots [Fintype K] [DecidableEq K]
    (h : RatFunc K) (P : K → Prop) [DecidablePred P]
    (hiff : ∀ O : Finset (Option K), O ∈ shortOrbitsFin h ↔ ∃ x : K, P x ∧ O = {some x}) :
    (shortOrbitsFin h).card = ((Finset.univ : Finset K).filter P).card := by
  have himg : (Finset.univ.filter P).image (fun x : K ↦ ({some x} : Finset (Option K))) =
      shortOrbitsFin h := by
    ext O; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hiff]
    exact ⟨fun ⟨x, hx, heq⟩ ↦ ⟨x, hx, heq.symm⟩, fun ⟨x, hx, heq⟩ ↦ ⟨x, hx, heq.symm⟩⟩
  rw [← himg, Finset.card_image_of_injective _ fun x y hxy ↦
    Option.some.inj (Finset.singleton_injective (by simpa using hxy))]

private lemma good_of_shortOrbitsFin_zero [Fintype K] [DecidableEq K]
    {h : RatFunc K} {r : ℕ} (hdeg : ratDeg h = r + 1) [IsGalois K⟮h⟯ (RatFunc K)]
    (hshort : (shortOrbitsFin h).card = 0) (hdvd : r + 1 ∣ Fintype.card K + 1) :
    (tSplitOne h).ncard = (Fintype.card K + 1) / (r + 1) ∧
      IsGoodRational h r ((Fintype.card K + 1) / (r + 1)) := by
  have hsplit := hdeg ▸ (ncard_tSplitOne_eq_div_of_card_shortOrbitsFin_eq_zero h hshort).2
  exact ⟨hsplit, (isGoodRational_iff_le_ncard_tSplitOne h r _).mpr
    ⟨hdeg, Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hdvd) (Nat.succ_pos r), hsplit.ge⟩⟩

private lemma good_of_shortOrbitsFin_one_or_two [Fintype K] [DecidableEq K]
    {h : RatFunc K} {r m : ℕ} (hdeg : ratDeg h = r + 1) [IsGalois K⟮h⟯ (RatFunc K)]
    (hshort : (shortOrbitsFin h).card = 1 ∨ (shortOrbitsFin h).card = 2) (hm : 0 < m)
    (hlt : m * (r + 1) < Fintype.card K + 1) (hle : Fintype.card K + 1 ≤ (m + 1) * (r + 1)) :
    (tSplitOne h).ncard = m ∧ IsGoodRational h r m := by
  have hsplit := ncard_tSplitOne_eq_ceil_sub_one_of_card_shortOrbitsFin_eq_one_or_two h hshort
  have hd0 : (0 : ℚ) < ↑(r + 1) := Nat.cast_pos.mpr (Nat.succ_pos r)
  have hceil : Nat.ceil ((Fintype.card K + 1 : ℚ) / ↑(r + 1)) = m + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero m), Nat.succ_sub_one, Nat.succ_eq_add_one,
      lt_div_iff₀ hd0, div_le_iff₀ hd0]
    exact ⟨by exact_mod_cast hlt, by exact_mod_cast hle⟩
  rw [hdeg, hceil, Nat.add_sub_cancel] at hsplit
  exact ⟨hsplit, (isGoodRational_iff_le_ncard_tSplitOne h r m).mpr ⟨hdeg, hm, hsplit.ge⟩⟩

end SharedHelpers

section PropositionGal1

variable {K : Type*} [Field K]

/-- The explicit degree-3 rational function `(X^3 - 3 w^2 X + w^3) / (X (X - w))` of
Section 5.2 `r = 2` construction (`maina.tex:1384-1387`). -/
noncomputable def gal1RatFunc (w : K) : RatFunc K :=
  (RatFunc.X ^ 3 - RatFunc.C (3 * w ^ 2) * RatFunc.X + RatFunc.C (w ^ 3)) /
    (RatFunc.X * (RatFunc.X - RatFunc.C w))

lemma gal1RatFunc_def (w : K) : gal1RatFunc w =
    (RatFunc.X ^ 3 - RatFunc.C (3 * w ^ 2) * RatFunc.X + RatFunc.C (w ^ 3)) /
      (RatFunc.X * (RatFunc.X - RatFunc.C w)) := by rfl

private lemma gal1_det_ne_zero {w : K} (hw : w ≠ 0) : (0 : K) * w - w ^ 2 * (-1) ≠ 0 := by
  simpa using pow_ne_zero 2 hw

private noncomputable def gal1Aut {w : K} (hw : w ≠ 0) : RatFunc K ≃ₐ[K] RatFunc K :=
  RatFunc.mobiusAutOf (gal1_det_ne_zero hw)

private lemma gal1Aut_X {w : K} (hw : w ≠ 0) :
    gal1Aut hw RatFunc.X = RatFunc.mobiusOf 0 (w ^ 2) (-1) w := RatFunc.mobiusAutOf_X _

private lemma gal1Aut_sq_X {w : K} (hw : w ≠ 0) :
    (gal1Aut hw ^ 2) RatFunc.X = RatFunc.mobiusOf (-w ^ 2) (w ^ 3) (-w) 0 := by
  rw [sq, AlgEquiv.mul_apply, gal1Aut_X, gal1Aut, RatFunc.mobiusAutOf_mobiusOf]; ring_nf

private lemma orderOf_gal1Aut {w : K} (hw : w ≠ 0) : orderOf (gal1Aut hw) = 3 := by
  have hcube : gal1Aut hw ^ 3 = 1 := RatFunc.algEquiv_ext <| by
    rw [AlgEquiv.one_apply, show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one, AlgEquiv.mul_apply,
      gal1Aut_sq_X hw, gal1Aut, RatFunc.mobiusAutOf_mobiusOf, RatFunc.mobiusOf_def,
      show (-w ^ 2) * 0 + w ^ 3 * (-1) = -w ^ 3 by ring,
      show (-w ^ 2) * w ^ 2 + w ^ 3 * w = 0 by ring,
      show (-w) * 0 + (0 : K) * (-1) = 0 by ring,
      show (-w) * w ^ 2 + (0 : K) * w = -w ^ 3 by ring]
    simp only [map_zero, zero_mul, add_zero, zero_add]
    exact mul_div_cancel_left₀ _ (C_ne_zero_of (neg_ne_zero.mpr (pow_ne_zero 3 hw)))
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime hcube fun h1 ↦ by
    rw [gal1Aut, RatFunc.mobiusAutOf_eq_one_iff] at h1; exact hw (sq_eq_zero_iff.mp h1.1)

private lemma gal1Aut_nonAffine {w : K} (hw : w ≠ 0) :
    ∀ u v : K, gal1Aut hw RatFunc.X ≠ RatFunc.C u * RatFunc.X + RatFunc.C v :=
  mobiusAutOf_nonAffine (gal1_det_ne_zero hw) (neg_ne_zero.mpr one_ne_zero)

private lemma gal1RatFunc_eq_galoisTraceRatFunc {w : K} (hw : w ≠ 0) :
    gal1RatFunc w = galoisTraceRatFunc (gal1Aut hw) 2 := by
  rw [gal1RatFunc_def, galoisTraceRatFunc_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one, AlgEquiv.one_apply, gal1Aut_X, gal1Aut_sq_X,
    RatFunc.mobiusOf_def, RatFunc.mobiusOf_def,
    show RatFunc.C (-1 : K) * RatFunc.X + RatFunc.C w = -(RatFunc.X - RatFunc.C w) by
      simp only [map_neg, map_one]; ring,
    show RatFunc.C (-w) * RatFunc.X + RatFunc.C 0 = -(RatFunc.C w * RatFunc.X) by
      simp only [map_neg, map_zero, add_zero]; ring]
  field_simp [RatFunc.X_ne_zero, X_sub_C_ne_zero w, C_ne_zero_of hw]
  simp only [map_zero, map_neg, map_mul, map_pow, map_ofNat]; ring

/-- For `w ≠ 0`, `gal1RatFunc w` has degree `3`, `K(x) / K(gal1RatFunc w)` is Galois, and its
Galois group has order `3`. -/
theorem gal1RatFunc_isGalois {w : K} (hw : w ≠ 0) :
    ratDeg (gal1RatFunc w) = 3 ∧
      IsGalois K⟮gal1RatFunc w⟯ (RatFunc K) ∧
      Nat.card (RatFunc K ≃ₐ[K⟮gal1RatFunc w⟯] RatFunc K) = 3 :=
  galoisTrace_spec_triple (by omega : 1 ≤ 2) (orderOf_gal1Aut hw) (gal1Aut_nonAffine hw)
    (gal1RatFunc_eq_galoisTraceRatFunc hw)

private lemma ratEval_gal1Aut_X_eq_self_iff [DecidableEq K] {w : K} (hw : w ≠ 0)
    (a : Option K) :
    ratEval (gal1Aut hw RatFunc.X) a = a ↔
      ∃ x : K, a = some x ∧ x ^ 2 - w * x + w ^ 2 = 0 := by
  rw [gal1Aut_X hw,
    ratEval_mobiusOf_eq_self_iff (gal1_det_ne_zero hw) (neg_ne_zero.mpr one_ne_zero)]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

private lemma mem_shortOrbitsFin_gal1RatFunc_iff [Fintype K] [DecidableEq K] {w : K} (hw : w ≠ 0)
    (O : Finset (Option K)) :
    O ∈ shortOrbitsFin (gal1RatFunc w) ↔
      ∃ x : K, x ^ 2 - w * x + w ^ 2 = 0 ∧ O = {some x} := by
  have hord := orderOf_gal1Aut hw; have hna := gal1Aut_nonAffine hw
  rw [gal1RatFunc_eq_galoisTraceRatFunc hw]
  have := isGalois_galoisTraceRatFunc (by omega : 1 ≤ 2) hord hna
  have hdeg := ratDeg_galoisTraceRatFunc (by omega : 1 ≤ 2) hord hna
  refine mem_shortOrbitsFin_galoisTrace_iff (by omega : 1 ≤ 2) hord hna _
    (ratEval_gal1Aut_X_eq_self_iff hw) (fun O hO ↦ ?_) O
  obtain ⟨hOorb, hOlt⟩ := mem_shortOrbitsFin_iff.mp hO
  have hdvd : O.card ∣ 3 := by simpa [hdeg] using card_orbit_dvd_ratDeg _ hOorb
  have hpos := card_orbit_pos hOorb; rw [hdeg] at hOlt
  exact ((Nat.dvd_prime Nat.prime_three).mp hdvd).resolve_right (by omega)

private lemma three_eq_zero_iff_card_mod_three_eq_zero [Fintype K] :
    (3 : K) = 0 ↔ Fintype.card K % 3 = 0 := by
  obtain ⟨p, hcharP, n, hp, hq⟩ := FiniteField.card' (K := K)
  have : CharP K p := hcharP
  refine ⟨fun h3 ↦ ?_, fun hmod ↦ ?_⟩
  · have hp3 : p = 3 := ((Nat.dvd_prime Nat.prime_three).mp
      ((CharP.cast_eq_zero_iff K p 3).mp h3)).resolve_left hp.ne_one
    rw [hq, hp3]; exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (PNat.ne_zero n))
  · have hp3 : p = 3 := ((Nat.dvd_prime hp).mp (Nat.Prime.dvd_of_dvd_pow Nat.prime_three
      (hq ▸ Nat.dvd_of_mod_eq_zero hmod))).resolve_left (by decide) |>.symm
    simpa [hp3] using CharP.cast_eq_zero K p

private lemma card_roots_gal1_eq_one_of_mod_three_eq_zero [Fintype K] [DecidableEq K] {w : K}
    (hq : Fintype.card K % 3 = 0) :
    ((Finset.univ : Finset K).filter fun x ↦ x ^ 2 - w * x + w ^ 2 = 0).card = 1 := by
  have h3 := three_eq_zero_iff_card_mod_three_eq_zero.mpr hq
  rw [show (Finset.univ : Finset K).filter (fun x ↦ x ^ 2 - w * x + w ^ 2 = 0) = {-w} by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [show x ^ 2 - w * x + w ^ 2 = (x + w) ^ 2 by linear_combination -(w * x) * h3,
      sq_eq_zero_iff, add_eq_zero_iff_eq_neg], Finset.card_singleton]

private lemma unit_order_three_props {u : Kˣ} (hord : orderOf u = 3) :
    (u : K) ^ 3 = 1 ∧ (u : K) ≠ 1 ∧ (u : K) ^ 2 + (u : K) + 1 = 0 := by
  have hcube : (u : K) ^ 3 = 1 := by
    have h := pow_orderOf_eq_one u; rw [hord] at h; simpa using congrArg Units.val h
  have hne1 : (u : K) ≠ 1 := fun h1 ↦ by
    have : u = 1 := Units.ext h1; rw [this, orderOf_one] at hord; omega
  exact ⟨hcube, hne1, (mul_eq_zero.mp (by rw [show ((u : K) - 1) * ((u : K) ^ 2 + (u : K) + 1) =
    (u : K) ^ 3 - 1 by ring, hcube, sub_self])).resolve_left (sub_ne_zero.mpr hne1)⟩

private lemma gal1_root_iff_unit_order_three {w : K} (hw : w ≠ 0) (h3 : (3 : K) ≠ 0) (x : K) :
    x ^ 2 - w * x + w ^ 2 = 0 ↔ ∃ u : Kˣ, orderOf u = 3 ∧ x = -w * (u : K) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨fun hx ↦ ?_, fun ⟨u, hord, hx⟩ ↦
    hx ▸ by linear_combination w ^ 2 * (unit_order_three_props hord).2.2⟩
  have hx0 : x ≠ 0 := by rintro rfl; exact hw (sq_eq_zero_iff.mp (by simpa using hx))
  let u := Units.mk0 (-x / w) (div_ne_zero (neg_ne_zero.mpr hx0) hw)
  have hu_eq : (-x / w) ^ 2 + (-x / w) + 1 = 0 := by field_simp [hw]; linear_combination hx
  have hu_cube : u ^ 3 = 1 := Units.ext <| by
    change (-x / w) ^ 3 = 1; linear_combination (-x / w - 1) * hu_eq
  have hu_ne1 : u ≠ 1 := fun h1 ↦ h3 <| by
    have : -x / w = 1 := congrArg Units.val h1; rw [this] at hu_eq; linear_combination hu_eq
  exact ⟨u, orderOf_eq_prime hu_cube hu_ne1, by change x = -w * (-x / w); field_simp [hw]⟩

private lemma card_roots_gal1_eq_two_of_mod_three_eq_one [Fintype K] [DecidableEq K] {w : K}
    (hw : w ≠ 0) (hq : Fintype.card K % 3 = 1) :
    ((Finset.univ : Finset K).filter fun x ↦ x ^ 2 - w * x + w ^ 2 = 0).card = 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hord⟩ :=
    exists_prime_orderOf_dvd_card (G := Kˣ) 3 (by rw [Fintype.card_units]; omega)
  obtain ⟨hu_cube, hu_ne1, hu_sq⟩ := unit_order_three_props hord
  have hx12 : -w * (u : K) ≠ -w * (u : K) ^ 2 := fun heq ↦
    (mul_eq_zero.mp (by linear_combination -(mul_left_cancel₀ (neg_ne_zero.mpr hw) heq) :
      (u : K) * ((u : K) - 1) = 0)).elim u.ne_zero fun h1 ↦ hu_ne1 (sub_eq_zero.mp h1)
  rw [show (Finset.univ : Finset K).filter (fun x ↦ x ^ 2 - w * x + w ^ 2 = 0) =
      {-w * (u : K), -w * (u : K) ^ 2} by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [show x ^ 2 - w * x + w ^ 2 = (x - -w * (u : K)) * (x - -w * (u : K) ^ 2) by
      linear_combination -w * x * hu_sq - w ^ 2 * hu_cube, mul_eq_zero, sub_eq_zero, sub_eq_zero],
    Finset.card_pair hx12]

private lemma card_roots_gal1_eq_zero_of_mod_three_eq_two [Fintype K] [DecidableEq K] {w : K}
    (hw : w ≠ 0) (hq : Fintype.card K % 3 = 2) :
    ((Finset.univ : Finset K).filter fun x ↦ x ^ 2 - w * x + w ^ 2 = 0).card = 0 := by
  have h3 : (3 : K) ≠ 0 := fun h0 ↦ by
    have := three_eq_zero_iff_card_mod_three_eq_zero.mp h0; omega
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx; obtain ⟨u, hord, _⟩ := (gal1_root_iff_unit_order_three hw h3 x).mp hx
  have hdvd := orderOf_dvd_card (x := u); rw [hord, Fintype.card_units] at hdvd; omega

/-- **Section 5.2 `r = 2` (`maina.tex:1392`)**: when `Fintype.card K % 3 = 0`
(equivalently `q = 3 ^ m`), `# T¹_split(h) = q / 3` and `h` is `(2, q / 3)`-good. -/
theorem gal1RatFunc_mod_three_eq_zero [Fintype K] [DecidableEq K] {w : K} (hw : w ≠ 0)
    (hq : Fintype.card K % 3 = 0) :
    (tSplitOne (gal1RatFunc w)).ncard = Fintype.card K / 3 ∧
      IsGoodRational (gal1RatFunc w) 2 (Fintype.card K / 3) := by
  have := (gal1RatFunc_isGalois hw).2.1; have h1lt : 1 < Fintype.card K := Fintype.one_lt_card
  exact good_of_shortOrbitsFin_one_or_two (gal1RatFunc_isGalois hw).1 (Or.inl <| by
    rw [card_shortOrbitsFin_eq_card_roots _ _ (mem_shortOrbitsFin_gal1RatFunc_iff hw),
      card_roots_gal1_eq_one_of_mod_three_eq_zero hq]) (by omega) (by omega) (by omega)

/-- Prime-power phrasing `q = 3 ^ m` of Section 5.2 `r = 2` (`maina.tex:1392`). -/
theorem gal1RatFunc_eq_three_pow [Fintype K] [DecidableEq K] {w : K} (hw : w ≠ 0) {m : ℕ}
    (hq : Fintype.card K = 3 ^ m) :
    (tSplitOne (gal1RatFunc w)).ncard = Fintype.card K / 3 ∧
      IsGoodRational (gal1RatFunc w) 2 (Fintype.card K / 3) := by
  have hm0 : m ≠ 0 := by have := Fintype.one_lt_card (α := K); rintro rfl; simp at this hq; omega
  exact gal1RatFunc_mod_three_eq_zero hw (hq ▸ Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 hm0))

/-- **Section 5.2 `r = 2` (`maina.tex:1393`)**: when `Fintype.card K % 3 = 1`
(incl. `q = 2 ^ (2 * k)`), `# T¹_split(h) = (q - 1) / 3` and `h` is `(2, (q - 1) / 3)`-good. -/
theorem gal1RatFunc_mod_three_eq_one [Fintype K] [DecidableEq K] {w : K} (hw : w ≠ 0)
    (hq : Fintype.card K % 3 = 1) :
    (tSplitOne (gal1RatFunc w)).ncard = (Fintype.card K - 1) / 3 ∧
      IsGoodRational (gal1RatFunc w) 2 ((Fintype.card K - 1) / 3) := by
  have := (gal1RatFunc_isGalois hw).2.1; have h1lt : 1 < Fintype.card K := Fintype.one_lt_card
  exact good_of_shortOrbitsFin_one_or_two (gal1RatFunc_isGalois hw).1 (Or.inr <| by
    rw [card_shortOrbitsFin_eq_card_roots _ _ (mem_shortOrbitsFin_gal1RatFunc_iff hw),
      card_roots_gal1_eq_two_of_mod_three_eq_one hw hq]) (by omega) (by omega) (by omega)

/-- Characteristic-2 even-degree corollary `q = 2 ^ (2 * k)` of Proposition
Section 5.2 `r = 2` (`maina.tex:1393`). -/
theorem gal1RatFunc_two_pow_even [Fintype K] [DecidableEq K] {w : K} (hw : w ≠ 0) {k : ℕ}
    (hq : Fintype.card K = 2 ^ (2 * k)) :
    (tSplitOne (gal1RatFunc w)).ncard = (Fintype.card K - 1) / 3 ∧
      IsGoodRational (gal1RatFunc w) 2 ((Fintype.card K - 1) / 3) :=
  gal1RatFunc_mod_three_eq_one hw (by rw [hq, pow_mul]; norm_num [Nat.pow_mod])

/-- **Section 5.2 `r = 2` (`maina.tex:1394`)**: when `Fintype.card K % 3 = 2`,
`# T¹_split(h) = (q + 1) / 3` and `h` is `(2, (q + 1) / 3)`-good. -/
theorem gal1RatFunc_mod_three_eq_two [Fintype K] [DecidableEq K] {w : K} (hw : w ≠ 0)
    (hq : Fintype.card K % 3 = 2) :
    (tSplitOne (gal1RatFunc w)).ncard = (Fintype.card K + 1) / 3 ∧
      IsGoodRational (gal1RatFunc w) 2 ((Fintype.card K + 1) / 3) := by
  have := (gal1RatFunc_isGalois hw).2.1
  exact good_of_shortOrbitsFin_zero (gal1RatFunc_isGalois hw).1 (by
    rw [card_shortOrbitsFin_eq_card_roots _ _ (mem_shortOrbitsFin_gal1RatFunc_iff hw),
      card_roots_gal1_eq_zero_of_mod_three_eq_two hw hq]) (by omega)

/-- Bundled **Section 5.2 `r = 2` (`maina.tex:1384-1396`)**. -/
theorem proposition_gal1 [Fintype K] [DecidableEq K] {w : K} (hw : w ≠ 0) :
    IsGalois K⟮gal1RatFunc w⟯ (RatFunc K) ∧
      ratDeg (gal1RatFunc w) = 3 ∧
      (Fintype.card K % 3 = 0 →
        (tSplitOne (gal1RatFunc w)).ncard = Fintype.card K / 3 ∧
          IsGoodRational (gal1RatFunc w) 2 (Fintype.card K / 3)) ∧
      (Fintype.card K % 3 = 1 →
        (tSplitOne (gal1RatFunc w)).ncard = (Fintype.card K - 1) / 3 ∧
          IsGoodRational (gal1RatFunc w) 2 ((Fintype.card K - 1) / 3)) ∧
      (Fintype.card K % 3 = 2 →
        (tSplitOne (gal1RatFunc w)).ncard = (Fintype.card K + 1) / 3 ∧
          IsGoodRational (gal1RatFunc w) 2 ((Fintype.card K + 1) / 3)) :=
  ⟨(gal1RatFunc_isGalois hw).2.1, (gal1RatFunc_isGalois hw).1,
    gal1RatFunc_mod_three_eq_zero hw, gal1RatFunc_mod_three_eq_one hw,
    gal1RatFunc_mod_three_eq_two hw⟩

end PropositionGal1

section PropositionGal2

variable {K : Type*} [Field K]

/-- The explicit degree-4 rational function
`(4 X^4 - 12 d^2 X^2 + 8 d^3 X - d^4) / (2 X (X - d) (2 X - d))` of the Section 5.2 `r = 3`
construction (`maina.tex:1418-1422`). -/
noncomputable def gal2RatFunc (d : K) : RatFunc K :=
  (RatFunc.C 4 * RatFunc.X ^ 4 - RatFunc.C (12 * d ^ 2) * RatFunc.X ^ 2 +
      RatFunc.C (8 * d ^ 3) * RatFunc.X - RatFunc.C (d ^ 4)) /
    (RatFunc.C 2 * RatFunc.X * (RatFunc.X - RatFunc.C d) *
      (RatFunc.C 2 * RatFunc.X - RatFunc.C d))

lemma gal2RatFunc_def (d : K) : gal2RatFunc d =
    (RatFunc.C 4 * RatFunc.X ^ 4 - RatFunc.C (12 * d ^ 2) * RatFunc.X ^ 2 +
      RatFunc.C (8 * d ^ 3) * RatFunc.X - RatFunc.C (d ^ 4)) /
    (RatFunc.C 2 * RatFunc.X * (RatFunc.X - RatFunc.C d) *
      (RatFunc.C 2 * RatFunc.X - RatFunc.C d)) := by rfl

lemma two_ne_zero_of_odd_card [Fintype K] (hodd : Odd (Fintype.card K)) : (2 : K) ≠ 0 := by
  have hmod : Fintype.card K % 2 = 1 := Nat.odd_iff.mp hodd
  have hchar : ringChar K ≠ 2 := fun h2 ↦ by
    have := FiniteField.even_card_iff_char_two.mp h2; omega
  intro h2z; have hdvd := (CharP.cast_eq_zero_iff K (ringChar K) 2).mp (by simpa using h2z)
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
  · exact hchar (((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hp.ne_one)
  · rw [h0, zero_dvd_iff] at hdvd; norm_num at hdvd

private lemma gal2_det_ne_zero (h2 : (2 : K) ≠ 0) {d : K} (hd : d ≠ 0) :
    (0 : K) * (2 * d) - d ^ 2 * (-2) ≠ 0 := by
  rw [show (0 : K) * (2 * d) - d ^ 2 * (-2) = 2 * d ^ 2 by ring]
  exact mul_ne_zero h2 (pow_ne_zero 2 hd)

private noncomputable def gal2Aut (h2 : (2 : K) ≠ 0) {d : K} (hd : d ≠ 0) :
    RatFunc K ≃ₐ[K] RatFunc K := RatFunc.mobiusAutOf (gal2_det_ne_zero h2 hd)

private lemma gal2Aut_X (h2 : (2 : K) ≠ 0) {d : K} (hd : d ≠ 0) :
    gal2Aut h2 hd RatFunc.X = RatFunc.mobiusOf 0 (d ^ 2) (-2) (2 * d) := RatFunc.mobiusAutOf_X _

private lemma gal2Aut_sq_X (h2 : (2 : K) ≠ 0) {d : K} (hd : d ≠ 0) :
    (gal2Aut h2 hd ^ 2) RatFunc.X = RatFunc.mobiusOf (-d) (d ^ 2) (-2) d := by
  rw [sq, AlgEquiv.mul_apply, gal2Aut_X, gal2Aut, RatFunc.mobiusAutOf_mobiusOf,
    ← mobiusOf_mul_left (mul_ne_zero h2 hd) (-d) (d ^ 2) (-2) d]
  congr 1 <;> ring

private lemma gal2Aut_cube_X (h2 : (2 : K) ≠ 0) {d : K} (hd : d ≠ 0) :
    (gal2Aut h2 hd ^ 3) RatFunc.X = RatFunc.mobiusOf (2 * d) (-d ^ 2) 2 0 := by
  rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one, AlgEquiv.mul_apply, gal2Aut_sq_X h2 hd,
    gal2Aut, RatFunc.mobiusAutOf_mobiusOf,
    ← mobiusOf_mul_left (neg_ne_zero.mpr hd) (2 * d) (-d ^ 2) 2 0]
  congr 1 <;> ring

private lemma orderOf_gal2Aut (h2 : (2 : K) ≠ 0) {d : K} (hd : d ≠ 0) :
    orderOf (gal2Aut h2 hd) = 4 := by
  have hpow4 : gal2Aut h2 hd ^ 4 = 1 := RatFunc.algEquiv_ext <| by
    rw [AlgEquiv.one_apply, show (4 : ℕ) = 1 + 3 by decide, pow_add, pow_one, AlgEquiv.mul_apply,
      gal2Aut_cube_X h2 hd, gal2Aut, RatFunc.mobiusAutOf_mobiusOf, RatFunc.mobiusOf_def,
      show (2 * d) * 0 + (-d ^ 2) * (-2) = 2 * d ^ 2 by ring,
      show (2 * d) * d ^ 2 + (-d ^ 2) * (2 * d) = 0 by ring,
      show (2 : K) * 0 + 0 * (-2) = 0 by ring,
      show (2 : K) * d ^ 2 + 0 * (2 * d) = 2 * d ^ 2 by ring]
    simp only [map_zero, zero_mul, add_zero, zero_add]
    exact mul_div_cancel_left₀ _ (C_ne_zero_of (mul_ne_zero h2 (pow_ne_zero 2 hd)))
  have hsq_ne : gal2Aut h2 hd ^ 2 ≠ 1 := fun h1 ↦ by
    have hX := congrArg (fun σ : RatFunc K ≃ₐ[K] RatFunc K ↦ σ RatFunc.X) h1
    rw [gal2Aut_sq_X h2 hd, AlgEquiv.one_apply] at hX
    have hdet2 : (-d) * d - d ^ 2 * (-2) ≠ 0 := by
      rw [show (-d) * d - d ^ 2 * (-2) = d ^ 2 by ring]; exact pow_ne_zero 2 hd
    exact neg_ne_zero.mpr h2 ((RatFunc.mobiusOf_eq_X_iff hdet2).mp hX).2.1
  refine orderOf_eq_of_pow_and_pow_div_prime hpow4 fun p hp hdvd ↦ ?_
  rw [show (4 : ℕ) = 2 ^ 2 by decide] at hdvd
  have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)).resolve_left
    hp.ne_one
  subst hp2; simpa using hsq_ne

private lemma gal2Aut_nonAffine (h2 : (2 : K) ≠ 0) {d : K} (hd : d ≠ 0) :
    ∀ u v : K, gal2Aut h2 hd RatFunc.X ≠ RatFunc.C u * RatFunc.X + RatFunc.C v :=
  mobiusAutOf_nonAffine (gal2_det_ne_zero h2 hd) (neg_ne_zero.mpr h2)

private lemma gal2RatFunc_eq_galoisTraceRatFunc (h2 : (2 : K) ≠ 0) {d : K} (hd : d ≠ 0) :
    gal2RatFunc d = galoisTraceRatFunc (gal2Aut h2 hd) 3 := by
  rw [gal2RatFunc_def, galoisTraceRatFunc_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, AlgEquiv.one_apply,
    gal2Aut_X, gal2Aut_sq_X, gal2Aut_cube_X, RatFunc.mobiusOf_def, RatFunc.mobiusOf_def,
    RatFunc.mobiusOf_def]
  let D : RatFunc K := RatFunc.C 2 * RatFunc.X * (RatFunc.X - RatFunc.C d) *
    (RatFunc.C 2 * RatFunc.X - RatFunc.C d)
  have h2Xd : (RatFunc.C 2 * RatFunc.X - RatFunc.C d : RatFunc K) ≠ 0 := by
    simpa [sub_eq_add_neg, map_neg] using
      RatFunc.C_mul_X_add_C_ne_zero (K := K) (c := 2) (d := -d) (Or.inl h2)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero_of h2) RatFunc.X_ne_zero)
    (X_sub_C_ne_zero d)) h2Xd
  have hmul : ∀ {a b} (c : RatFunc K), b ≠ 0 → D = b * c → a / b * D = a * c := fun c hb hbc ↦ by
    rw [hbc, ← mul_assoc, div_mul_cancel₀ _ hb]
  change _ / D = _
  rw [div_eq_iff hD, add_mul, add_mul, add_mul,
    hmul (-RatFunc.X * (RatFunc.C 2 * RatFunc.X - RatFunc.C d))
      (RatFunc.C_mul_X_add_C_ne_zero (Or.inl (neg_ne_zero.mpr h2)))
      (by dsimp only [D]; simp only [map_neg, map_mul, map_ofNat]; ring),
    hmul (-(RatFunc.C 2 * RatFunc.X * (RatFunc.X - RatFunc.C d)))
      (RatFunc.C_mul_X_add_C_ne_zero (Or.inl (neg_ne_zero.mpr h2)))
      (by dsimp only [D]; simp only [map_neg, map_ofNat]; ring),
    hmul ((RatFunc.X - RatFunc.C d) * (RatFunc.C 2 * RatFunc.X - RatFunc.C d))
      (by simpa using mul_ne_zero (C_ne_zero_of h2) RatFunc.X_ne_zero)
      (by dsimp only [D]; simp only [map_zero, add_zero]; ring)]
  dsimp only [D]; simp only [map_zero, zero_mul, zero_add, map_neg, map_mul, map_pow, map_ofNat]
  ring

/-- For odd `q` and `d ≠ 0`, `gal2RatFunc d` has degree `4`, `K(x) / K(gal2RatFunc d)` is Galois,
and its Galois group has order `4`. -/
theorem gal2RatFunc_isGalois [Fintype K] (hodd : Odd (Fintype.card K)) {d : K} (hd : d ≠ 0) :
    ratDeg (gal2RatFunc d) = 4 ∧
      IsGalois K⟮gal2RatFunc d⟯ (RatFunc K) ∧
      Nat.card (RatFunc K ≃ₐ[K⟮gal2RatFunc d⟯] RatFunc K) = 4 :=
  have h2 := two_ne_zero_of_odd_card hodd
  galoisTrace_spec_triple (by omega : 1 ≤ 3) (orderOf_gal2Aut h2 hd) (gal2Aut_nonAffine h2 hd)
    (gal2RatFunc_eq_galoisTraceRatFunc h2 hd)

private lemma ratEval_gal2Aut_X_eq_self_iff [DecidableEq K] (h2 : (2 : K) ≠ 0) {d : K}
    (hd : d ≠ 0) (a : Option K) :
    ratEval (gal2Aut h2 hd RatFunc.X) a = a ↔
      ∃ x : K, a = some x ∧ 2 * x ^ 2 - 2 * d * x + d ^ 2 = 0 := by
  rw [gal2Aut_X h2 hd, ratEval_mobiusOf_eq_self_iff (gal2_det_ne_zero h2 hd) (neg_ne_zero.mpr h2)]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

private lemma ratEval_gal2Aut_sq_X_eq_self_iff [DecidableEq K] (h2 : (2 : K) ≠ 0) {d : K}
    (hd : d ≠ 0) (a : Option K) :
    ratEval ((gal2Aut h2 hd ^ 2) RatFunc.X) a = a ↔
      ∃ x : K, a = some x ∧ 2 * x ^ 2 - 2 * d * x + d ^ 2 = 0 := by
  have hdet2 : (-d) * d - d ^ 2 * (-2) ≠ 0 := by
    rw [show (-d) * d - d ^ 2 * (-2) = d ^ 2 by ring]; exact pow_ne_zero 2 hd
  rw [gal2Aut_sq_X h2 hd, ratEval_mobiusOf_eq_self_iff hdet2 (neg_ne_zero.mpr h2)]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

private lemma mem_shortOrbitsFin_gal2RatFunc_iff [Fintype K] [DecidableEq K]
    (hodd : Odd (Fintype.card K)) {d : K} (hd : d ≠ 0) (O : Finset (Option K)) :
    O ∈ shortOrbitsFin (gal2RatFunc d) ↔
      ∃ x : K, 2 * x ^ 2 - 2 * d * x + d ^ 2 = 0 ∧ O = {some x} := by
  have h2 := two_ne_zero_of_odd_card hodd
  have hord := orderOf_gal2Aut h2 hd; have hna := gal2Aut_nonAffine h2 hd
  rw [gal2RatFunc_eq_galoisTraceRatFunc h2 hd]
  have := isGalois_galoisTraceRatFunc (by omega : 1 ≤ 3) hord hna
  have hdeg := ratDeg_galoisTraceRatFunc (by omega : 1 ≤ 3) hord hna
  obtain ⟨hmem_orb, hfix_orb⟩ := galoisTrace_orbit_facts (by omega : 1 ≤ 3) hord hna
  refine mem_shortOrbitsFin_galoisTrace_iff (by omega : 1 ≤ 3) hord hna _
    (ratEval_gal2Aut_X_eq_self_iff h2 hd) (fun O hO ↦ ?_) O
  obtain ⟨hOorb, hOlt⟩ := mem_shortOrbitsFin_iff.mp hO
  have hdvd : O.card ∣ 4 := by simpa [hdeg] using card_orbit_dvd_ratDeg _ hOorb
  have hpos := card_orbit_pos hOorb; rw [hdeg] at hOlt
  by_contra hne1
  have hne3 : O.card ≠ 3 := fun h3 ↦ by simp [h3] at hdvd
  have h2card : O.card = 2 := by have := Nat.le_of_dvd (by decide) hdvd; omega
  obtain ⟨a, rfl⟩ := mem_orbitsFin_iff.mp hOorb
  let b := ratEval (gal2Aut h2 hd RatFunc.X) a; have hb_mem := hmem_orb a
  have hb_ne : b ≠ a := fun heq ↦ by rw [hfix_orb heq, Finset.card_singleton] at h2card; omega
  have hpair : placeOrbitFin (galoisTraceRatFunc (gal2Aut h2 hd) 3) a = {a, b} :=
    (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨mem_placeOrbitFin_self _ _,
      Finset.singleton_subset_iff.mpr hb_mem⟩) (by rw [Finset.card_pair hb_ne.symm, h2card])).symm
  have hc_mem : ratEval (gal2Aut h2 hd RatFunc.X) b ∈
      placeOrbitFin (galoisTraceRatFunc (gal2Aut h2 hd) 3) a := by
    rw [(placeOrbitFin_eq_iff _ a b).mpr hb_mem]; exact hmem_orb b
  rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hc_mem
  rcases hc_mem with hca | hcb
  · obtain ⟨x, rfl, hx⟩ := (ratEval_gal2Aut_sq_X_eq_self_iff h2 hd a).mp
      (by rw [sq, AlgEquiv.mul_apply, ratEval_algEquiv, hca])
    exact hb_ne ((ratEval_gal2Aut_X_eq_self_iff h2 hd (some x)).mpr ⟨x, rfl, hx⟩)
  · rw [(placeOrbitFin_eq_iff _ a b).mpr hb_mem, hfix_orb hcb, Finset.card_singleton] at h2card
    omega

private lemma card_roots_gal2_eq_card_sqrts_neg_one [Fintype K] [DecidableEq K] (h2 : (2 : K) ≠ 0)
    {d : K} (hd : d ≠ 0) :
    ((Finset.univ : Finset K).filter fun x ↦ 2 * x ^ 2 - 2 * d * x + d ^ 2 = 0).card =
      ((Finset.univ : Finset K).filter fun u : K ↦ u ^ 2 = -1).card := by
  let e : K ≃ K :=
    { toFun := fun x ↦ (2 * x - d) / d, invFun := fun u ↦ d * (u + 1) / 2
      left_inv := fun x ↦ by field_simp [h2, hd]; ring
      right_inv := fun u ↦ by field_simp [h2, hd]; ring }
  refine Finset.card_equiv e fun x ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_fn_mk, e]
  conv_rhs => rw [div_pow, div_eq_iff (pow_ne_zero 2 hd), neg_one_mul, ← sub_eq_zero,
    sub_neg_eq_add, show (2 * x - d) ^ 2 + d ^ 2 = 2 * (2 * x ^ 2 - 2 * d * x + d ^ 2) by ring,
    mul_eq_zero]
  exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left h2⟩

private lemma card_roots_gal2_eq_zero_of_mod_four_eq_three [Fintype K] [DecidableEq K] {d : K}
    (hd : d ≠ 0) (hq : Fintype.card K % 4 = 3) :
    ((Finset.univ : Finset K).filter fun x ↦ 2 * x ^ 2 - 2 * d * x + d ^ 2 = 0).card = 0 := by
  have h2 := two_ne_zero_of_odd_card (K := K) (Nat.odd_iff.mpr (by omega))
  rw [card_roots_gal2_eq_card_sqrts_neg_one h2 hd, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro u _ hu
  exact (by rw [FiniteField.isSquare_neg_one_iff]; omega : ¬ IsSquare (-1 : K))
    ⟨u, by rw [← sq, hu]⟩

private lemma card_roots_gal2_eq_two_of_mod_four_eq_one [Fintype K] [DecidableEq K] {d : K}
    (hd : d ≠ 0) (hq : Fintype.card K % 4 = 1) :
    ((Finset.univ : Finset K).filter fun x ↦ 2 * x ^ 2 - 2 * d * x + d ^ 2 = 0).card = 2 := by
  have h2 := two_ne_zero_of_odd_card (K := K) (Nat.odd_iff.mpr (by omega))
  rw [card_roots_gal2_eq_card_sqrts_neg_one h2 hd]
  obtain ⟨i, hi⟩ := FiniteField.isSquare_neg_one_iff.mpr (by omega : Fintype.card K % 4 ≠ 3)
  have hi_sq : i ^ 2 = -1 := by rw [sq, ← hi]
  have hi_ne : i ≠ -i := fun heq ↦ (by rintro rfl; simp at hi_sq : i ≠ 0)
    ((mul_eq_zero.mp (by linear_combination heq : 2 * i = 0)).resolve_left h2)
  rw [show (Finset.univ : Finset K).filter (fun u : K ↦ u ^ 2 = -1) = {i, -i} by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [← hi_sq, sq_eq_sq_iff_eq_or_eq_neg], Finset.card_pair hi_ne]

/-- **Section 5.2 `r = 3` (`maina.tex:1436`)**: when `Fintype.card K % 4 = 3`,
`# T¹_split(h) = (q + 1) / 4` and `h` is `(3, (q + 1) / 4)`-good. -/
theorem gal2RatFunc_mod_four_eq_three [Fintype K] [DecidableEq K] {d : K} (hd : d ≠ 0)
    (hq : Fintype.card K % 4 = 3) :
    (tSplitOne (gal2RatFunc d)).ncard = (Fintype.card K + 1) / 4 ∧
      IsGoodRational (gal2RatFunc d) 3 ((Fintype.card K + 1) / 4) := by
  have hodd : Odd (Fintype.card K) := Nat.odd_iff.mpr (by omega)
  have := (gal2RatFunc_isGalois hodd hd).2.1
  exact good_of_shortOrbitsFin_zero (gal2RatFunc_isGalois hodd hd).1 (by
    rw [card_shortOrbitsFin_eq_card_roots _ _ (mem_shortOrbitsFin_gal2RatFunc_iff hodd hd),
      card_roots_gal2_eq_zero_of_mod_four_eq_three hd hq]) (by omega)

/-- **Section 5.2 `r = 3` (`maina.tex:1435`)**: when `Fintype.card K % 4 = 1`,
`# T¹_split(h) = (q - 1) / 4` and `h` is `(3, (q - 1) / 4)`-good. -/
theorem gal2RatFunc_mod_four_eq_one [Fintype K] [DecidableEq K] {d : K} (hd : d ≠ 0)
    (hq : Fintype.card K % 4 = 1) :
    (tSplitOne (gal2RatFunc d)).ncard = (Fintype.card K - 1) / 4 ∧
      IsGoodRational (gal2RatFunc d) 3 ((Fintype.card K - 1) / 4) := by
  have hodd : Odd (Fintype.card K) := Nat.odd_iff.mpr (by omega)
  have := (gal2RatFunc_isGalois hodd hd).2.1
  have h1lt : 1 < Fintype.card K := Fintype.one_lt_card
  exact good_of_shortOrbitsFin_one_or_two (gal2RatFunc_isGalois hodd hd).1 (Or.inr <| by
    rw [card_shortOrbitsFin_eq_card_roots _ _ (mem_shortOrbitsFin_gal2RatFunc_iff hodd hd),
      card_roots_gal2_eq_two_of_mod_four_eq_one hd hq]) (by omega) (by omega) (by omega)

/-- Bundled **Section 5.2 `r = 3` (`maina.tex:1418-1438`)**. -/
theorem proposition_gal2 [Fintype K] [DecidableEq K] (hodd : Odd (Fintype.card K)) {d : K}
    (hd : d ≠ 0) :
    IsGalois K⟮gal2RatFunc d⟯ (RatFunc K) ∧
      ratDeg (gal2RatFunc d) = 4 ∧
      (Fintype.card K % 4 = 3 →
        (tSplitOne (gal2RatFunc d)).ncard = (Fintype.card K + 1) / 4 ∧
          IsGoodRational (gal2RatFunc d) 3 ((Fintype.card K + 1) / 4)) ∧
      (Fintype.card K % 4 = 1 →
        (tSplitOne (gal2RatFunc d)).ncard = (Fintype.card K - 1) / 4 ∧
          IsGoodRational (gal2RatFunc d) 3 ((Fintype.card K - 1) / 4)) :=
  ⟨(gal2RatFunc_isGalois hodd hd).2.1, (gal2RatFunc_isGalois hodd hd).1,
    gal2RatFunc_mod_four_eq_three hd, gal2RatFunc_mod_four_eq_one hd⟩

end PropositionGal2

section RemarkField

variable {K : Type*} [Field K]

/-- **Section 5.2 sharpness (`maina.tex:1390-1438`)**: `gal1RatFunc w` attains the upper bound
`⌊(q + 1) / deg h⌋` across all prime powers `q` (in particular whenever `q % 3 ≠ 0`). -/
theorem ncard_tSplitOne_gal1RatFunc_eq_floor_div [Fintype K] [DecidableEq K]
    {w : K} (hw : w ≠ 0) :
    (tSplitOne (gal1RatFunc w)).ncard =
      Nat.floor ((Fintype.card K + 1 : ℚ) / ratDeg (gal1RatFunc w)) := by
  rw [(gal1RatFunc_isGalois hw).1, show Nat.floor ((Fintype.card K + 1 : ℚ) / (3 : ℕ)) =
      (Fintype.card K + 1) / 3 by simpa [Nat.cast_add, Nat.cast_one] using
        Rat.natFloor_natCast_div_natCast (Fintype.card K + 1) 3]
  rcases (by omega : Fintype.card K % 3 = 0 ∨ Fintype.card K % 3 = 1 ∨
      Fintype.card K % 3 = 2) with h0 | h1 | h2
  · rw [(gal1RatFunc_mod_three_eq_zero hw h0).1]; omega
  · rw [(gal1RatFunc_mod_three_eq_one hw h1).1]; omega
  · rw [(gal1RatFunc_mod_three_eq_two hw h2).1]

/-- **Section 5.2 sharpness (`maina.tex:1390-1438`)**: `gal2RatFunc d` attains the upper bound
`⌊(q + 1) / deg h⌋` for every odd prime power `q`. -/
theorem ncard_tSplitOne_gal2RatFunc_eq_floor_div [Fintype K] [DecidableEq K]
    (hodd : Odd (Fintype.card K)) {d : K} (hd : d ≠ 0) :
    (tSplitOne (gal2RatFunc d)).ncard =
      Nat.floor ((Fintype.card K + 1 : ℚ) / ratDeg (gal2RatFunc d)) := by
  rw [(gal2RatFunc_isGalois hodd hd).1, show Nat.floor ((Fintype.card K + 1 : ℚ) / (4 : ℕ)) =
      (Fintype.card K + 1) / 4 by simpa [Nat.cast_add, Nat.cast_one] using
        Rat.natFloor_natCast_div_natCast (Fintype.card K + 1) 4]
  have h2 : Fintype.card K % 2 = 1 := Nat.odd_iff.mp hodd
  rcases (by omega : Fintype.card K % 4 = 1 ∨ Fintype.card K % 4 = 3) with h1 | h3
  · rw [(gal2RatFunc_mod_four_eq_one hd h1).1]; omega
  · rw [(gal2RatFunc_mod_four_eq_three hd h3).1]

private lemma gal1_coprime_data {w : K} (hw : w ≠ 0) :
    let f : K[X] := Polynomial.X ^ 3 - Polynomial.C (3 * w ^ 2) * Polynomial.X +
      Polynomial.C (w ^ 3)
    let g : K[X] := Polynomial.X * (Polynomial.X - Polynomial.C w)
    IsCoprime f g ∧ g ≠ 0 ∧ f.natDegree = 3 ∧ g.natDegree = 2 ∧
      gal1RatFunc w = algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g := by
  intro f g; have hw3 := pow_ne_zero 3 hw
  have hf0 : f.eval 0 ≠ 0 := by simpa [f] using hw3
  have hfw : f.eval w ≠ 0 := by
    rw [show f.eval w = -w ^ 3 by simp [f]; ring]; exact neg_ne_zero.mpr hw3
  have h1 : (Polynomial.C (-(3 * w ^ 2)) * Polynomial.X + Polynomial.C (w ^ 3) : K[X]).natDegree
      ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  refine ⟨IsCoprime.mul_right (by simpa using isCoprime_sub_C_of_eval_ne_zero hf0)
      (isCoprime_sub_C_of_eval_ne_zero hfw),
    mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero w),
    by rw [show f = Polynomial.X ^ 3 + (Polynomial.C (-(3 * w ^ 2)) * Polynomial.X +
          Polynomial.C (w ^ 3)) by simp [f]; ring,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt
          (h1.trans_lt (by rw [Polynomial.natDegree_X_pow]; omega)), Polynomial.natDegree_X_pow],
    by dsimp only [g]; rw [Polynomial.natDegree_mul Polynomial.X_ne_zero
        (Polynomial.X_sub_C_ne_zero w), Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C],
    by rw [gal1RatFunc_def]; simp [f, g, RatFunc.algebraMap_X, RatFunc.algebraMap_C]⟩

private lemma gal2_coprime_data (h2 : (2 : K) ≠ 0) {d : K} (hd : d ≠ 0) :
    let f : K[X] := Polynomial.C 4 * Polynomial.X ^ 4 -
      Polynomial.C (12 * d ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (8 * d ^ 3) * Polynomial.X - Polynomial.C (d ^ 4)
    let g : K[X] := Polynomial.C 2 * Polynomial.X * (Polynomial.X - Polynomial.C d) *
      (Polynomial.C 2 * Polynomial.X - Polynomial.C d)
    IsCoprime f g ∧ g ≠ 0 ∧ f.natDegree = 4 ∧ g.natDegree = 3 ∧
      gal2RatFunc d = algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g := by
  intro f g; have hd4 := pow_ne_zero 4 hd
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have hf0 : f.eval 0 ≠ 0 := by rw [show f.eval 0 = -d ^ 4 by simp [f]]; exact neg_ne_zero.mpr hd4
  have hfd : f.eval d ≠ 0 := by
    rw [show f.eval d = -d ^ 4 by simp [f]; ring]; exact neg_ne_zero.mpr hd4
  have hfd2 : f.eval (d / 2) ≠ 0 := by
    rw [show f.eval (d / 2) = d ^ 4 / 4 by simp [f]; field_simp [h2]; ring]
    exact div_ne_zero hd4 h4
  have hunit2 : IsCoprime f (Polynomial.C (2 : K)) :=
    ⟨0, Polynomial.C 2⁻¹, by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ h2, map_one]⟩
  have hlin : Polynomial.C 2 * Polynomial.X - Polynomial.C d =
      Polynomial.C 2 * (Polynomial.X - Polynomial.C (d / 2)) := by
    simp only [mul_sub, ← map_mul, mul_div_cancel₀ _ h2]
  have h2X_ne := mul_ne_zero (Polynomial.C_ne_zero.mpr h2) Polynomial.X_ne_zero
  have h2Xd_ne : (Polynomial.C (2 : K) * Polynomial.X - Polynomial.C d) ≠ 0 := by
    rw [hlin]; exact mul_ne_zero (Polynomial.C_ne_zero.mpr h2) (Polynomial.X_sub_C_ne_zero _)
  let tail : K[X] := Polynomial.C (-(12 * d ^ 2)) * Polynomial.X ^ 2 +
    Polynomial.C (8 * d ^ 3) * Polynomial.X + Polynomial.C (-d ^ 4)
  have htail : tail.natDegree ≤ 2 := (Polynomial.natDegree_add_le _ _).trans <| max_le
    ((Polynomial.natDegree_add_le _ _).trans <| max_le ((Polynomial.natDegree_C_mul_le _ _).trans
      (by simp)) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))) (by simp)
  refine ⟨IsCoprime.mul_right (IsCoprime.mul_right (IsCoprime.mul_right hunit2
      (by simpa using isCoprime_sub_C_of_eval_ne_zero hf0)) (isCoprime_sub_C_of_eval_ne_zero hfd))
      (by rw [hlin]; exact IsCoprime.mul_right hunit2 (isCoprime_sub_C_of_eval_ne_zero hfd2)),
    mul_ne_zero (mul_ne_zero h2X_ne (Polynomial.X_sub_C_ne_zero d)) h2Xd_ne,
    by rw [show f = Polynomial.C (4 : K) * Polynomial.X ^ 4 + tail by simp [f, tail]; ring,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt
          (by rw [Polynomial.natDegree_C_mul_X_pow 4 4 h4]; omega),
        Polynomial.natDegree_C_mul_X_pow 4 4 h4],
    by dsimp only [g]; rw [Polynomial.natDegree_mul
          (mul_ne_zero h2X_ne (Polynomial.X_sub_C_ne_zero d)) h2Xd_ne,
        Polynomial.natDegree_mul h2X_ne (Polynomial.X_sub_C_ne_zero d),
        Polynomial.natDegree_C_mul h2, Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C,
        hlin, Polynomial.natDegree_C_mul h2, Polynomial.natDegree_X_sub_C],
    by rw [gal2RatFunc_def]; simp [f, g, RatFunc.algebraMap_X, RatFunc.algebraMap_C]⟩

/-- `gal1RatFunc w` has poles at both `none` (`∞`) and `some 0` (`0`), hence is not
Möbius-equivalent to any polynomial (`maina.tex:1413-1457`). -/
theorem gal1RatFunc_pole_none_and_zero [DecidableEq K] {w : K} (hw : w ≠ 0) :
    ratEval (gal1RatFunc w) none = none ∧ ratEval (gal1RatFunc w) (some 0) = none := by
  obtain ⟨hcop, hg_ne, hdf, hdg, heq⟩ := gal1_coprime_data hw
  exact ⟨by rw [heq, ratEval_of_div_none hcop hg_ne, hdf, hdg]; simp,
    by rw [heq, ratEval_of_div_some hcop hg_ne 0]; simp⟩

/-- `gal1RatFunc w` is not equivalent under left linear fractional transformations to any
polynomial `p ∈ K[X]`. -/
theorem gal1RatFunc_not_adjoin_eq_polynomial {w : K} (hw : w ≠ 0) (p : K[X]) :
    K⟮gal1RatFunc w⟯ ≠ K⟮algebraMap K[X] (RatFunc K) p⟯ := by
  classical
  have hne := gal1RatFunc_pole_none_and_zero hw
  exact not_adjoin_eq_polynomial_of_pole_none_and_some
    (fun ⟨c, hc⟩ ↦ by simpa [hc] using hne.1) 0 hne.1 hne.2 p

/-- `gal2RatFunc d` has poles at both `none` (`∞`) and `some 0` (`0`), hence is not
Möbius-equivalent to any polynomial (`maina.tex:1413-1457`). -/
theorem gal2RatFunc_pole_none_and_zero [DecidableEq K] (h2 : (2 : K) ≠ 0) {d : K} (hd : d ≠ 0) :
    ratEval (gal2RatFunc d) none = none ∧ ratEval (gal2RatFunc d) (some 0) = none := by
  obtain ⟨hcop, hg_ne, hdf, hdg, heq⟩ := gal2_coprime_data h2 hd
  exact ⟨by rw [heq, ratEval_of_div_none hcop hg_ne, hdf, hdg]; simp,
    by rw [heq, ratEval_of_div_some hcop hg_ne 0]; simp⟩

/-- `gal2RatFunc d` is not equivalent under left linear fractional transformations to any
polynomial `p ∈ K[X]`. -/
theorem gal2RatFunc_not_adjoin_eq_polynomial (h2 : (2 : K) ≠ 0) {d : K} (hd : d ≠ 0)
    (p : K[X]) :
    K⟮gal2RatFunc d⟯ ≠ K⟮algebraMap K[X] (RatFunc K) p⟯ := by
  classical
  have hne := gal2RatFunc_pole_none_and_zero h2 hd
  exact not_adjoin_eq_polynomial_of_pole_none_and_some
    (fun ⟨c, hc⟩ ↦ by simpa [hc] using hne.1) 0 hne.1 hne.2 p

private lemma adjoin_inv_eq_self (h : RatFunc K) : K⟮h⁻¹⟯ = K⟮h⟯ := le_antisymm
  (IntermediateField.adjoin_simple_le_iff.mpr
    (inv_mem (IntermediateField.mem_adjoin_simple_self K h)))
  (IntermediateField.adjoin_simple_le_iff.mpr
    (by simpa using inv_mem (IntermediateField.mem_adjoin_simple_self K h⁻¹)))

private lemma optimal_lrc_of_galois_full [Fintype K] [DecidableEq K] {h₀ : RatFunc K}
    {r l : ℕ} (hr : 1 ≤ r) {t : ℕ} (ht1 : 1 ≤ t) (htl : t ≤ l)
    (hlen_eq : (r + 1) * l = Fintype.card K + 1) (hgood_rat : IsGoodRational h₀ r l)
    (hnonpoly : ∀ p : K[X], K⟮h₀⟯ ≠ K⟮algebraMap K[X] (RatFunc K) p⟯) :
    ∃ (h : RatFunc K) (A : Fin l → Finset (Option K)) (hgood : IsGoodRationalFor h r l A)
      (b : K),
      (h = h₀ ∨ h = h₀⁻¹) ∧
      (∀ p : K[X], K⟮h⟯ ≠ K⟮algebraMap K[X] (RatFunc K) p⟯) ∧
      Fintype.card (evalIndex A) = Fintype.card K + 1 ∧
      Module.finrank K (goodRationalCode h hr t hgood b) = r * t ∧
      TauCeti.IsOptimalLRC (goodRationalCode h hr t hgood b) r := by
  rw [isGoodRational_def] at hgood_rat; obtain ⟨A₀, hgood₀⟩ := hgood_rat
  obtain ⟨b, hb | hb⟩ :=
    exists_not_mem_range_ratEval_or_inv hgood₀.isGood (by rw [hgood₀.ratDeg_eq]; omega)
  · exact ⟨h₀, A₀, hgood₀, b, Or.inl rfl, hnonpoly,
      by rw [card_evalIndex hgood₀.card_eq hgood₀.pairwise_disjoint, hlen_eq],
      finrank_goodRationalCode hr htl hgood₀ hb,
      isOptimalLRC_goodRationalCode hr ht1 htl hgood₀ hb⟩
  · have hgood_inv := (isGoodRationalFor_inv_iff h₀ r l A₀).mpr hgood₀
    refine ⟨h₀⁻¹, A₀, hgood_inv, b, Or.inr rfl,
      fun p ↦ by rw [adjoin_inv_eq_self]; exact hnonpoly p,
      by rw [card_evalIndex hgood_inv.card_eq hgood_inv.pairwise_disjoint, hlen_eq],
      finrank_goodRationalCode hr htl hgood_inv hb,
      isOptimalLRC_goodRationalCode hr ht1 htl hgood_inv hb⟩

/-- **Section 5.2 full-length LRCs (`maina.tex:1413-1457`)**: over any finite field `K` with
`q ≡ 2 (mod 3)`, `gal1RatFunc w` (or its reciprocal `(gal1RatFunc w)⁻¹`) yields optimal
`(q + 1, 2 * t, 2)`-LRCs of full projective-line length `q + 1` for all `1 ≤ t ≤ (q + 1) / 3`. -/
theorem optimal_lrc_over_field_gal1 [Fintype K] [DecidableEq K] (hq : Fintype.card K % 3 = 2)
    {w : K} (hw : w ≠ 0) {t : ℕ} (ht1 : 1 ≤ t) (htl : t ≤ (Fintype.card K + 1) / 3) :
    ∃ (h : RatFunc K) (A : Fin ((Fintype.card K + 1) / 3) → Finset (Option K))
      (hgood : IsGoodRationalFor h 2 ((Fintype.card K + 1) / 3) A) (b : K),
      (h = gal1RatFunc w ∨ h = (gal1RatFunc w)⁻¹) ∧
      (∀ p : K[X], K⟮h⟯ ≠ K⟮algebraMap K[X] (RatFunc K) p⟯) ∧
      Fintype.card (evalIndex A) = Fintype.card K + 1 ∧
      Module.finrank K (goodRationalCode h (by omega : 1 ≤ 2) t hgood b) = 2 * t ∧
      TauCeti.IsOptimalLRC (goodRationalCode h (by omega : 1 ≤ 2) t hgood b) 2 :=
  optimal_lrc_of_galois_full (by omega : 1 ≤ 2) ht1 htl (by omega)
    (gal1RatFunc_mod_three_eq_two hw hq).2 (gal1RatFunc_not_adjoin_eq_polynomial hw)

/-- **Section 5.2 full-length LRCs (`maina.tex:1413-1457`)**: over any finite field `K` with
`q ≡ 3 (mod 4)`, `gal2RatFunc d` (or its reciprocal `(gal2RatFunc d)⁻¹`) yields optimal
`(q + 1, 3 * t, 3)`-LRCs of full projective-line length `q + 1` for all `1 ≤ t ≤ (q + 1) / 4`. -/
theorem optimal_lrc_over_field_gal2 [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 3)
    {d : K} (hd : d ≠ 0) {t : ℕ} (ht1 : 1 ≤ t) (htl : t ≤ (Fintype.card K + 1) / 4) :
    ∃ (h : RatFunc K) (A : Fin ((Fintype.card K + 1) / 4) → Finset (Option K))
      (hgood : IsGoodRationalFor h 3 ((Fintype.card K + 1) / 4) A) (b : K),
      (h = gal2RatFunc d ∨ h = (gal2RatFunc d)⁻¹) ∧
      (∀ p : K[X], K⟮h⟯ ≠ K⟮algebraMap K[X] (RatFunc K) p⟯) ∧
      Fintype.card (evalIndex A) = Fintype.card K + 1 ∧
      Module.finrank K (goodRationalCode h (by omega : 1 ≤ 3) t hgood b) = 3 * t ∧
      TauCeti.IsOptimalLRC (goodRationalCode h (by omega : 1 ≤ 3) t hgood b) 3 :=
  optimal_lrc_of_galois_full (by omega : 1 ≤ 3) ht1 htl (by omega)
    (gal2RatFunc_mod_four_eq_three hd hq).2 (gal2RatFunc_not_adjoin_eq_polynomial
      (two_ne_zero_of_odd_card (Nat.odd_iff.mpr (by omega))) hd)

end RemarkField

section RemarkFamiliesAndWitnesses

private lemma mod_eq_one_of_forall_prime_dvd {d : ℕ} (hd : 2 ≤ d) :
    ∀ m : ℕ, 1 ≤ m → (∀ p : ℕ, Nat.Prime p → p ∣ m → p % d = 1) → m % d = 1 := by
  intro m; induction m using Nat.strong_induction_on with | ind n ih =>
  intro hn1 hn
  by_cases h1 : n = 1
  · subst h1; exact Nat.mod_eq_of_lt hd
  · let p := n.minFac; have hp := Nat.minFac_prime h1; have hpdvd := Nat.minFac_dvd n
    have hk := ih (n / p) (Nat.div_lt_self hn1 hp.one_lt)
      (Nat.div_pos (Nat.le_of_dvd hn1 hpdvd) hp.pos) fun q hq hqd ↦
        hn q hq (dvd_trans hqd (Nat.div_dvd_of_dvd hpdvd))
    rw [← Nat.mul_div_cancel' hpdvd, Nat.mul_mod, hn p hp hpdvd, hk, one_mul, Nat.mod_eq_of_lt hd]

private lemma exists_prime_gt_mod_eq_sub_one {d : ℕ} (hd : d = 3 ∨ d = 4) (N : ℕ) :
    ∃ p : ℕ, N < p ∧ Nat.Prime p ∧ p % d = d - 1 := by
  let M : ℕ := d * (N + 1).factorial - 1; have hfac := Nat.factorial_pos (N + 1)
  have hd1 : 1 ≤ d := by rcases hd with rfl | rfl <;> decide
  have hm1 : 1 ≤ d * (N + 1).factorial := Nat.mul_pos hd1 hfac
  have hM_mod : M % d = d - 1 := by
    rw [show M = d * ((N + 1).factorial - 1) + (d - 1) by
        dsimp only [M]; zify [hm1, hfac, hd1]; ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hd1 zero_lt_one)]
  have hne1 : ¬ ∀ p : ℕ, Nat.Prime p → p ∣ M → p % d = 1 := fun hall ↦ by
    have h2 : 2 ≤ d * (N + 1).factorial :=
      (by omega : 2 ≤ d).trans (Nat.le_mul_of_pos_right d hfac)
    have := mod_eq_one_of_forall_prime_dvd (by omega : 2 ≤ d) M (by omega) hall
    rcases hd with rfl | rfl <;> omega
  push Not at hne1; obtain ⟨p, hp, hpdvd, hpne1⟩ := hne1
  refine ⟨p, ?_, hp, ?_⟩
  · by_contra! hle
    exact hp.not_dvd_one ((Nat.dvd_add_right hpdvd).mp ((Nat.sub_add_cancel hm1).symm ▸
      dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos (by omega)) d))
  · rcases hd with rfl | rfl
    · have : p % 3 ≠ 0 := fun h0 ↦ by have := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hpdvd; omega
      omega
    · have : p % 2 ≠ 0 := fun h0 ↦ by have := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hpdvd; omega
      omega

/-- **Section 5.2 full-length LRCs (`maina.tex:1413-1457`)**: infinite family of optimal
`(p + 1, 2 * t, 2)`-LRCs over `ZMod p` with `p > N` and `p ≡ 2 (mod 3)`. -/
theorem optimal_lrc_family_gal1 (N : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), N < p ∧ p % 3 = 2 ∧
      ∀ {t : ℕ}, 1 ≤ t → t ≤ (p + 1) / 3 →
        ∃ (h : RatFunc (ZMod p)) (A : Fin ((p + 1) / 3) → Finset (Option (ZMod p)))
          (hgood : IsGoodRationalFor h 2 ((p + 1) / 3) A) (b : ZMod p),
          (h = gal1RatFunc (1 : ZMod p) ∨ h = (gal1RatFunc (1 : ZMod p))⁻¹) ∧
          (∀ q : (ZMod p)[X],
            (ZMod p)⟮h⟯ ≠ (ZMod p)⟮algebraMap (ZMod p)[X] (RatFunc (ZMod p)) q⟯) ∧
          Fintype.card (evalIndex A) = p + 1 ∧
          Module.finrank (ZMod p) (goodRationalCode h (by omega : 1 ≤ 2) t hgood b) = 2 * t ∧
          TauCeti.IsOptimalLRC (goodRationalCode h (by omega : 1 ≤ 2) t hgood b) 2 := by
  obtain ⟨p, hgt, hp, hmod⟩ := exists_prime_gt_mod_eq_sub_one (Or.inl rfl) N
  refine ⟨p, ⟨hp⟩, hgt, hmod, fun {t} ht1 htl ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩; have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hsplit := (gal1RatFunc_mod_three_eq_two (w := (1 : ZMod p)) one_ne_zero (by omega)).1
  have hgood_rat : IsGoodRational (gal1RatFunc (1 : ZMod p)) 2 ((p + 1) / 3) :=
    (isGoodRational_iff_le_ncard_tSplitOne _ 2 _).mpr ⟨(gal1RatFunc_isGalois one_ne_zero).1,
      Nat.div_pos (by omega) (by decide), by rw [hsplit, hcard]⟩
  simpa [hcard] using optimal_lrc_of_galois_full (by omega : 1 ≤ 2) ht1 htl (by omega)
    hgood_rat (gal1RatFunc_not_adjoin_eq_polynomial one_ne_zero)

/-- **Section 5.2 full-length LRCs (`maina.tex:1413-1457`)**: infinite family of optimal
`(p + 1, 3 * t, 3)`-LRCs over `ZMod p` with `p > N` and `p ≡ 3 (mod 4)`. -/
theorem optimal_lrc_family_gal2 (N : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), N < p ∧ p % 4 = 3 ∧
      ∀ {t : ℕ}, 1 ≤ t → t ≤ (p + 1) / 4 →
        ∃ (h : RatFunc (ZMod p)) (A : Fin ((p + 1) / 4) → Finset (Option (ZMod p)))
          (hgood : IsGoodRationalFor h 3 ((p + 1) / 4) A) (b : ZMod p),
          (h = gal2RatFunc (1 : ZMod p) ∨ h = (gal2RatFunc (1 : ZMod p))⁻¹) ∧
          (∀ q : (ZMod p)[X],
            (ZMod p)⟮h⟯ ≠ (ZMod p)⟮algebraMap (ZMod p)[X] (RatFunc (ZMod p)) q⟯) ∧
          Fintype.card (evalIndex A) = p + 1 ∧
          Module.finrank (ZMod p) (goodRationalCode h (by omega : 1 ≤ 3) t hgood b) = 3 * t ∧
          TauCeti.IsOptimalLRC (goodRationalCode h (by omega : 1 ≤ 3) t hgood b) 3 := by
  obtain ⟨p, hgt, hp, hmod⟩ := exists_prime_gt_mod_eq_sub_one (Or.inr rfl) N
  refine ⟨p, ⟨hp⟩, hgt, hmod, fun {t} ht1 htl ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩; have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hodd : Odd (Fintype.card (ZMod p)) := Nat.odd_iff.mpr (by omega)
  have hsplit := (gal2RatFunc_mod_four_eq_three (d := (1 : ZMod p)) one_ne_zero (by omega)).1
  have hgood_rat : IsGoodRational (gal2RatFunc (1 : ZMod p)) 3 ((p + 1) / 4) :=
    (isGoodRational_iff_le_ncard_tSplitOne _ 3 _).mpr ⟨(gal2RatFunc_isGalois hodd one_ne_zero).1,
      Nat.div_pos (by omega) (by decide), by rw [hsplit, hcard]⟩
  simpa [hcard] using optimal_lrc_of_galois_full (by omega : 1 ≤ 3) ht1 htl (by omega)
    hgood_rat (gal2RatFunc_not_adjoin_eq_polynomial (two_ne_zero_of_odd_card hodd) one_ne_zero)

private lemma witness_of_full_coprime {p r : ℕ} [Fact p.Prime] {h : RatFunc (ZMod p)}
    {f g : (ZMod p)[X]} (hr : 1 ≤ r) (hdeg : ratDeg h = r + 1)
    (hsplit : (tSplitOne h).ncard = 2) (hcop : IsCoprime f g) (hg : g ≠ 0)
    (hfg : g.natDegree < f.natDegree) (heq : h = algebraMap _ _ f / algebraMap _ _ g)
    (hroots : ∀ x : ZMod p, f.eval x ≠ 0)
    (hnonpoly : ∀ q : (ZMod p)[X],
      (ZMod p)⟮h⟯ ≠ (ZMod p)⟮algebraMap (ZMod p)[X] (RatFunc (ZMod p)) q⟯) :
    ∃ (A : Fin 2 → Finset (Option (ZMod p))) (hgood : IsGoodRationalFor h r 2 A),
      (∀ a : Option (ZMod p), ratEval h a ≠ some 0) ∧
      (∀ q : (ZMod p)[X],
        (ZMod p)⟮h⟯ ≠ (ZMod p)⟮algebraMap (ZMod p)[X] (RatFunc (ZMod p)) q⟯) ∧
      Fintype.card (evalIndex A) = (r + 1) * 2 ∧
      Module.finrank (ZMod p) (goodRationalCode h hr 1 hgood 0) = r ∧
      (goodRationalCode h hr 1 hgood 0 : Set (evalIndex A → ZMod p)).hammingMinDist =
        (r + 1) * 2 - r + 1 ∧
      TauCeti.IsOptimalLRC (goodRationalCode h hr 1 hgood 0) r := by
  have hgood_rat := (isGoodRational_iff_le_ncard_tSplitOne h r 2).mpr ⟨hdeg, by decide, hsplit.ge⟩
  rw [isGoodRational_def] at hgood_rat; obtain ⟨A, hgood⟩ := hgood_rat
  have hb : ∀ a : Option (ZMod p), ratEval h a ≠ some 0 := fun a ↦ by
    rw [heq]; cases a with
    | none => rw [ratEval_of_div_none hcop hg]; simp [hfg]
    | some x => rw [ratEval_of_div_some hcop hg x]; split_ifs with hx <;>
        simp [div_eq_zero_iff, hroots x, hx]
  exact ⟨A, hgood, hb, hnonpoly, card_evalIndex hgood.card_eq hgood.pairwise_disjoint,
    by simpa using finrank_goodRationalCode hr (by decide : 1 ≤ 2) hgood hb,
    by rw [hammingMinDist_goodRationalCode hr le_rfl (by decide : 1 ≤ 2) hgood hb]; omega,
    isOptimalLRC_goodRationalCode hr le_rfl (by decide : 1 ≤ 2) hgood hb⟩

local instance instFactPrimeFiveGal : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance instFactPrimeSevenGal : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- Concrete witness over `ZMod 5` (`5 ≡ 2 (mod 3)`): `gal1RatFunc 1` avoids `b = 0` and yields
an optimal `[6, 2, 5]_5`-LRC of locality `2` that is not equivalent to any polynomial. -/
theorem witness_gal1_zmod_five :
    ∃ (A : Fin 2 → Finset (Option (ZMod 5)))
      (hgood : IsGoodRationalFor (gal1RatFunc (1 : ZMod 5)) 2 2 A),
      (∀ a : Option (ZMod 5), ratEval (gal1RatFunc (1 : ZMod 5)) a ≠ some 0) ∧
      (∀ p : (ZMod 5)[X],
        (ZMod 5)⟮gal1RatFunc (1 : ZMod 5)⟯ ≠
          (ZMod 5)⟮algebraMap (ZMod 5)[X] (RatFunc (ZMod 5)) p⟯) ∧
      Fintype.card (evalIndex A) = 6 ∧
      Module.finrank (ZMod 5)
        (goodRationalCode (gal1RatFunc (1 : ZMod 5)) (by omega : 1 ≤ 2) 1 hgood 0) = 2 ∧
      (goodRationalCode (gal1RatFunc (1 : ZMod 5)) (by omega : 1 ≤ 2) 1 hgood 0 :
        Set (evalIndex A → ZMod 5)).hammingMinDist = 5 ∧
      TauCeti.IsOptimalLRC
        (goodRationalCode (gal1RatFunc (1 : ZMod 5)) (by omega : 1 ≤ 2) 1 hgood 0) 2 := by
  have hcard5 := ZMod.card 5
  obtain ⟨hcop, hg_ne, hdf, hdg, heq⟩ := gal1_coprime_data (w := (1 : ZMod 5)) one_ne_zero
  exact witness_of_full_coprime (by omega : 1 ≤ 2) (gal1RatFunc_isGalois one_ne_zero).1
    (by simpa [hcard5] using
      (gal1RatFunc_mod_three_eq_two (w := (1 : ZMod 5)) one_ne_zero (by rw [hcard5])).1)
    hcop hg_ne (by omega) heq (fun x ↦ by
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, one_pow, mul_one]
      fin_cases x <;> decide)
    (gal1RatFunc_not_adjoin_eq_polynomial one_ne_zero)

/-- Concrete witness over `ZMod 7` (`7 ≡ 3 (mod 4)`): `gal2RatFunc 1` avoids `b = 0` and yields
an optimal `[8, 3, 6]_7`-LRC of locality `3` that is not equivalent to any polynomial. -/
theorem witness_gal2_zmod_seven :
    ∃ (A : Fin 2 → Finset (Option (ZMod 7)))
      (hgood : IsGoodRationalFor (gal2RatFunc (1 : ZMod 7)) 3 2 A),
      (∀ a : Option (ZMod 7), ratEval (gal2RatFunc (1 : ZMod 7)) a ≠ some 0) ∧
      (∀ p : (ZMod 7)[X],
        (ZMod 7)⟮gal2RatFunc (1 : ZMod 7)⟯ ≠
          (ZMod 7)⟮algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) p⟯) ∧
      Fintype.card (evalIndex A) = 8 ∧
      Module.finrank (ZMod 7)
        (goodRationalCode (gal2RatFunc (1 : ZMod 7)) (by omega : 1 ≤ 3) 1 hgood 0) = 3 ∧
      (goodRationalCode (gal2RatFunc (1 : ZMod 7)) (by omega : 1 ≤ 3) 1 hgood 0 :
        Set (evalIndex A → ZMod 7)).hammingMinDist = 6 ∧
      TauCeti.IsOptimalLRC
        (goodRationalCode (gal2RatFunc (1 : ZMod 7)) (by omega : 1 ≤ 3) 1 hgood 0) 3 := by
  have hcard7 := ZMod.card 7; have h2 : (2 : ZMod 7) ≠ 0 := by decide
  have hodd : Odd (Fintype.card (ZMod 7)) := by rw [hcard7]; decide
  obtain ⟨hcop, hg_ne, hdf, hdg, heq⟩ := gal2_coprime_data h2 (d := (1 : ZMod 7)) one_ne_zero
  exact witness_of_full_coprime (by omega : 1 ≤ 3) (gal2RatFunc_isGalois hodd one_ne_zero).1
    (by simpa [hcard7] using
      (gal2RatFunc_mod_four_eq_three (d := (1 : ZMod 7)) one_ne_zero (by rw [hcard7])).1)
    hcop hg_ne (by omega) heq (fun x ↦ by
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
      fin_cases x <;> decide)
    (gal2RatFunc_not_adjoin_eq_polynomial h2 one_ne_zero)

end RemarkFamiliesAndWitnesses

section Comparison

variable {K : Type*} [Field K]

/-- For any polynomial `p : K[X]`, its rational degree equals `p.natDegree`. -/
theorem ratDeg_algebraMap_poly (p : K[X]) :
    ratDeg (algebraMap K[X] (RatFunc K) p) = p.natDegree := by
  rw [← div_one (algebraMap K[X] (RatFunc K) p), ← map_one (algebraMap K[X] (RatFunc K)),
    ratDeg_eq_max_natDegree_of_isCoprime isCoprime_one_right one_ne_zero,
    Polynomial.natDegree_one, max_eq_left (Nat.zero_le _)]

/-- Evaluating a polynomial `p : K[X]` at any finite point `some x` yields `some (p.eval x)`. -/
theorem ratEval_algebraMap_poly_some [DecidableEq K] (p : K[X]) (x : K) :
    ratEval (algebraMap K[X] (RatFunc K) p) (some x) = some (p.eval x) := by
  rw [← div_one (algebraMap K[X] (RatFunc K) p), ← map_one (algebraMap K[X] (RatFunc K)),
    ratEval_of_div_some isCoprime_one_right one_ne_zero x]; simp

/-- Every non-constant polynomial `p : K[X]` has a pole at `∞` (`none`). -/
theorem ratEval_algebraMap_poly_none [DecidableEq K] {p : K[X]} (hp : 0 < p.natDegree) :
    ratEval (algebraMap K[X] (RatFunc K) p) none = none := by
  rw [← div_one (algebraMap K[X] (RatFunc K) p), ← map_one (algebraMap K[X] (RatFunc K)),
    ratEval_of_div_none isCoprime_one_right one_ne_zero, Polynomial.natDegree_one]; simp [hp]

/-- For any polynomial `p : K[X]` of degree `≥ 2`, `none` (`∞`) lies outside `T¹_split(p)`. -/
theorem none_notMem_tSplitOne_polynomial [DecidableEq K] {p : K[X]} (hp : 2 ≤ p.natDegree) :
    none ∉ tSplitOne (algebraMap K[X] (RatFunc K) p) := by
  intro hmem; rw [mem_tSplitOne_iff, ratDeg_algebraMap_poly] at hmem
  rw [show ratFiber (algebraMap K[X] (RatFunc K) p) none = {none} by
    ext a; cases a <;> simp [mem_ratFiber_iff,
      ratEval_algebraMap_poly_none (by omega : 0 < p.natDegree), ratEval_algebraMap_poly_some],
    Set.ncard_singleton] at hmem; omega

/-- **Section 5.2 Comparison (`maina.tex:1298-1457`)**: for any polynomial `p : K[X]` of degree
`r + 1` (`1 ≤ r`) over a finite field `K` of size `q`, every `(r + 1)`-fiber lies inside
`some '' K`, hence `# T¹_split(p) ≤ q / (r + 1)`. -/
theorem ncard_tSplitOne_polynomial_le_div [Fintype K] [DecidableEq K] {p : K[X]} {r : ℕ}
    (hr : 1 ≤ r) (hdeg : p.natDegree = r + 1) :
    (tSplitOne (algebraMap K[X] (RatFunc K) p)).ncard ≤ Fintype.card K / (r + 1) := by
  let h := algebraMap K[X] (RatFunc K) p
  have hrdeg : ratDeg h = r + 1 := by rw [ratDeg_algebraMap_poly, hdeg]
  rw [ncard_tSplitOne_eq_card_tSplitOneFin, Nat.le_div_iff_mul_le (by omega : 0 < r + 1)]
  calc (tSplitOneFin h).card * (r + 1) = ∑ b ∈ tSplitOneFin h, (ratFiberFin h b).card := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun b hb ↦ by
          rw [← Finset.mem_coe, coe_tSplitOneFin, mem_tSplitOne_iff,
            ncard_ratFiber_eq_card_ratFiberFin, hrdeg] at hb; exact hb.symm
    _ = ((tSplitOneFin h).biUnion (ratFiberFin h)).card := (Finset.card_biUnion fun b₁ _ b₂ _
        hne ↦ Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ hne <| by
          rw [← Finset.mem_coe, coe_ratFiberFin, mem_ratFiber_iff] at ha₁ ha₂
          exact ha₁.symm.trans ha₂).symm
    _ ≤ (Finset.univ.erase none : Finset (Option K)).card := Finset.card_le_card fun a ha ↦ by
        obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp ha
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩; rintro rfl
        rw [← Finset.mem_coe, coe_ratFiberFin, mem_ratFiber_iff,
          ratEval_algebraMap_poly_none (by omega)] at hab
        rw [← Finset.mem_coe, coe_tSplitOneFin] at hb
        exact none_notMem_tSplitOne_polynomial (by omega) (hab ▸ hb)
    _ = Fintype.card K := by simp [Finset.card_erase_of_mem]

/-- Any `(r, l)`-good polynomial `p : K[X]` (`1 ≤ r`) over a finite field `K` yields a code of
length at most `q = Fintype.card K`, strictly less than `q + 1`. -/
theorem polynomial_isGoodRational_length_le_card [Fintype K] [DecidableEq K] {p : K[X]}
    {r l : ℕ} (hr : 1 ≤ r) {A : Fin l → Finset (Option K)}
    (hgood : IsGoodRationalFor (algebraMap K[X] (RatFunc K) p) r l A) :
    Fintype.card (evalIndex A) ≤ Fintype.card K := by
  have hdeg : p.natDegree = r + 1 := by simpa [ratDeg_algebraMap_poly] using hgood.ratDeg_eq
  have hl_le := ((isGoodRational_iff_le_ncard_tSplitOne _ r l).mp
    ((isGoodRational_def _ r l).mpr ⟨A, hgood⟩)).2.2
  rw [card_evalIndex hgood.card_eq hgood.pairwise_disjoint]
  exact (Nat.mul_le_mul_left (r + 1)
    (hl_le.trans (ncard_tSplitOne_polynomial_le_div hr hdeg))).trans
      (Nat.mul_div_le (Fintype.card K) (r + 1))

omit [Field K] in
/-- In the classical affine Tamo--Barg polynomial setting, `l` disjoint `(r + 1)`-blocks inside
`K` satisfy `(r + 1) * l ≤ Fintype.card K`. -/
theorem tamo_barg_polynomial_blocks_length_le_card [Fintype K] {r l : ℕ}
    {A : Fin l → Finset K} (hcard : ∀ i, (A i).card = r + 1)
    (hdisj : Pairwise (fun i j ↦ Disjoint (A i) (A j))) :
    (r + 1) * l ≤ Fintype.card K := by
  classical
  rw [show (r + 1) * l = (Finset.univ.biUnion A).card by
    rw [Finset.card_biUnion fun i _ j _ hij ↦ hdisj hij]; simp [hcard, mul_comm]]
  exact Finset.card_le_univ _

private lemma strictly_beats_polynomial_of_full [Fintype K] [DecidableEq K] {h : RatFunc K}
    {r : ℕ} (hr : 1 ≤ r) (hs : (tSplitOne h).ncard = (Fintype.card K + 1) / (r + 1))
    (hdvd : r + 1 ∣ Fintype.card K + 1) (p : K[X]) {l : ℕ} {Aₚ : Fin l → Finset (Option K)}
    (hgoodₚ : IsGoodRationalFor (algebraMap K[X] (RatFunc K) p) r l Aₚ) :
    (tSplitOne (algebraMap K[X] (RatFunc K) p)).ncard < (tSplitOne h).ncard ∧
      Fintype.card (evalIndex Aₚ) < Fintype.card K + 1 := by
  have hpoly := ncard_tSplitOne_polynomial_le_div hr
    (by simpa [ratDeg_algebraMap_poly] using hgoodₚ.ratDeg_eq)
  have hlen := polynomial_isGoodRational_length_le_card hr hgoodₚ
  have hlt_mul : Fintype.card K / (r + 1) * (r + 1) <
      (Fintype.card K + 1) / (r + 1) * (r + 1) := by
    rw [Nat.div_mul_cancel hdvd]; exact (Nat.div_mul_le_self _ _).trans_lt (Nat.lt_succ_self _)
  exact ⟨lt_of_le_of_lt hpoly (hs ▸ Nat.lt_of_mul_lt_mul_right hlt_mul), by omega⟩

/-- **Section 5.2 Comparison (`maina.tex:1398-1415`, `r = 2`)**: when `q ≡ 2 (mod 3)`,
`gal1RatFunc w` strictly beats every `(2, l)`-good polynomial `p : K[X]` in both `# T¹_split`
(`(q + 1) / 3 > q / 3`) and LRC block length (`q + 1 > Fintype.card (evalIndex Aₚ)`). -/
theorem gal1RatFunc_strictly_beats_polynomial [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 3 = 2) {w : K} (hw : w ≠ 0) (p : K[X]) {l : ℕ}
    {Aₚ : Fin l → Finset (Option K)}
    (hgoodₚ : IsGoodRationalFor (algebraMap K[X] (RatFunc K) p) 2 l Aₚ) :
    (tSplitOne (algebraMap K[X] (RatFunc K) p)).ncard < (tSplitOne (gal1RatFunc w)).ncard ∧
      Fintype.card (evalIndex Aₚ) < Fintype.card K + 1 :=
  strictly_beats_polynomial_of_full (by omega) (gal1RatFunc_mod_three_eq_two hw hq).1
    (by omega) p hgoodₚ

/-- **Section 5.2 Comparison (`maina.tex:1440-1457`, `r = 3`)**: when `q ≡ 3 (mod 4)`,
`gal2RatFunc d` strictly beats every `(3, l)`-good polynomial `p : K[X]` in both `# T¹_split`
(`(q + 1) / 4 > q / 4`) and LRC block length (`q + 1 > Fintype.card (evalIndex Aₚ)`). -/
theorem gal2RatFunc_strictly_beats_polynomial [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 3) {d : K} (hd : d ≠ 0) (p : K[X]) {l : ℕ}
    {Aₚ : Fin l → Finset (Option K)}
    (hgoodₚ : IsGoodRationalFor (algebraMap K[X] (RatFunc K) p) 3 l Aₚ) :
    (tSplitOne (algebraMap K[X] (RatFunc K) p)).ncard < (tSplitOne (gal2RatFunc d)).ncard ∧
      Fintype.card (evalIndex Aₚ) < Fintype.card K + 1 :=
  strictly_beats_polynomial_of_full (by omega) (gal2RatFunc_mod_four_eq_three hd hq).1
    (by omega) p hgoodₚ

end Comparison

end Papers.arxiv_2605_11465
