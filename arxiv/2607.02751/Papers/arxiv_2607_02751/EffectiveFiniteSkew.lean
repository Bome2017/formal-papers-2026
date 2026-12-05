module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "On Factoring
   Quantum-Plane Skew Polynomials over $\mathbb{Q}(ω)(t)$", arXiv:2607.02751,
   https://arxiv.org/abs/2607.02751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02751.EffectiveInterp

import Mathlib.Tactic.Linarith

/-!
# Effective Finite-Field Skew Factorization and Modular Recombination

This file provides the finite-field skew polynomial algorithms of **Proposition 10.1(c)** of
`arXiv:2607.02751`:
1. Exhaustive enumeration of monic skew polynomials of fixed degree over a finite field
   (`allFiniteSkewMonicOfDeg`) and decidable irreducibility testing (`isIrredFiniteSkew`);
2. Total computable complete factorization (`effFiniteSkewFactor`) in `L[x; σ]` for any finite
   field `L`;
3. Computable ordered modular recombination (`effModularRecombine`) forming ordered subproducts
   of modular factors of target degree `e` that right-divide `bar_g`.

## Main definitions

- `Papers.arxiv_2607_02751.allFiniteSkewMonicOfDeg`, `isIrredFiniteSkew`.
- `Papers.arxiv_2607_02751.effFiniteSkewFactor`, `orderedSublists`, `effModularRecombine`.

## Main results

- `Papers.arxiv_2607_02751.isIrredFiniteSkew_iff`, `comp_isIrredFiniteSkew`.
- `Papers.arxiv_2607_02751.effFiniteSkewFactor_spec`, `comp_effFiniteSkewFactor`.
- `Papers.arxiv_2607_02751.effModularRecombine_sound`, `comp_effModularRecombine`.
-/

public section

open scoped Polynomial NumberField
open TauCeti

namespace Papers.arxiv_2607_02751

section EffectiveFiniteSkewSection

/-! ### Helper Bridges Between `poly*` Predicates and `skewVal` -/

private theorem polyIsZero_iff_skewVal_eq_zero' {F L : Type*} [Field F] [Field L] [Algebra F L]
    {E : EffectiveField L} {σ : L ≃ₐ[F] L} (p : List E.Code) :
    polyIsZero E p = true ↔ skewVal E σ p = 0 := by
  rw [polyIsZero_iff]
  constructor
  · intro h; ext i; rw [skewVal_coeff, OreExtension.coeff_zero, ← polyVal_coeff, h]; simp
  · intro h; ext i; rw [polyVal_coeff, Polynomial.coeff_zero, ← skewVal_coeff (σ := σ), h]; simp

private theorem polyEqb_iff_skewVal_eq' {F L : Type*} [Field F] [Field L] [Algebra F L]
    {E : EffectiveField L} {σ : L ≃ₐ[F] L} (p q : List E.Code) :
    polyEqb E p q = true ↔ skewVal E σ p = skewVal E σ q := by
  rw [polyEqb_iff]
  constructor
  · intro h; ext i; rw [skewVal_coeff, skewVal_coeff, ← polyVal_coeff, ← polyVal_coeff, h]
  · intro h; ext i; rw [polyVal_coeff, polyVal_coeff, ← skewVal_coeff (σ := σ),
      ← skewVal_coeff (σ := σ), h]

private theorem polyDeg_eq_skew_degX' {F L : Type*} [Field F] [Field L] [Algebra F L]
    {E : EffectiveField L} {σ : L ≃ₐ[F] L} (p : List E.Code) :
    polyDeg E p = degX (skewVal E σ p) := by
  rw [polyDeg_eq_natDegree]
  apply le_antisymm
  · by_cases h0 : polyVal E p = 0
    · simp [h0]
    · have hne : (polyVal E p).coeff (polyVal E p).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr h0
      rw [polyVal_coeff, ← skewVal_coeff (σ := σ)] at hne
      exact le_degX_of_coeff_ne_zero hne
  · rw [degX_le_iff]; intro n hn; rw [skewVal_coeff, ← polyVal_coeff]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hn

private theorem polyIsMonic_iff_skew_isMonic' {F L : Type*} [Field F] [Field L] [Algebra F L]
    {E : EffectiveField L} {σ : L ≃ₐ[F] L} (p : List E.Code) :
    polyIsMonic E p = true ↔ IsMonic (skewVal E σ p) := by
  rw [polyIsMonic_iff]
  constructor
  · intro hM
    rw [isMonic_iff, ← coeff_degX, ← polyDeg_eq_skew_degX' (σ := σ), polyDeg_eq_natDegree,
      skewVal_coeff, ← polyVal_coeff, Polynomial.coeff_natDegree, hM.leadingCoeff]
  · intro hM
    rw [Polynomial.Monic, Polynomial.leadingCoeff, ← polyDeg_eq_natDegree,
      polyDeg_eq_skew_degX' (σ := σ), polyVal_coeff, ← skewVal_coeff (σ := σ), coeff_degX,
      hM.lcX_eq_one]

private theorem skewVal_polyMonicAssociate {F L : Type*} [Field F] [Field L] [Algebra F L]
    {E : EffectiveField L} {σ : L ≃ₐ[F] L} {p : List E.Code} (hp : skewVal E σ p ≠ 0) :
    skewVal E σ (polyMonicAssociate E p) = monicAssociate (skewVal E σ p) := by
  have hp_poly : polyVal E p ≠ 0 := fun h => hp ((polyIsZero_iff_skewVal_eq_zero' p).mp
    ((polyIsZero_iff E p).mpr h))
  obtain ⟨hEq, _⟩ := polyVal_monicAssociate E hp_poly
  have hlc : (polyVal E p).leadingCoeff = lcX (skewVal E σ p) := by
    rw [Polynomial.leadingCoeff, ← polyDeg_eq_natDegree, polyDeg_eq_skew_degX' (σ := σ),
      polyVal_coeff, ← skewVal_coeff (σ := σ), coeff_degX]
  have hlc_ne : lcX (skewVal E σ p) ≠ 0 := lcX_eq_zero.not.mpr hp
  have hmul : OreExtension.C (lcX (skewVal E σ p)) * skewVal E σ (polyMonicAssociate E p) =
      OreExtension.C (lcX (skewVal E σ p)) * monicAssociate (skewVal E σ p) := by
    rw [monicAssociate_mul_lcX _ hp]
    ext i
    rw [OreExtension.coeff_C_mul, skewVal_coeff, ← polyVal_coeff, hEq, Polynomial.coeff_C_mul,
      polyVal_coeff, ← skewVal_coeff (σ := σ), hlc, mul_inv_cancel_left₀ hlc_ne]
  have hcancel := congrArg (OreExtension.C (lcX (skewVal E σ p))⁻¹ * ·) hmul
  simpa [← mul_assoc, ← OreExtension.C_mul, inv_mul_cancel₀ hlc_ne, OreExtension.C_one] using
    hcancel

/-! ### Finite-Field Skew Irreducibility and Complete Factorization -/

/-- Enumerate all monic skew polynomial codes of exact degree `k` over a finite field `L`. -/
noncomputable def allFiniteSkewMonicOfDeg (L : Type*) [Field L] [Fintype L] :
    ℕ → List (List (effectiveFiniteField L).Code)
  | 0 => [[(effectiveFiniteField L).one]]
  | k + 1 =>
    (allFiniteSkewMonicOfDeg L k).flatMap fun tail =>
      (effectiveFiniteField_allCodes L).map fun c => c :: tail

private theorem mem_allFiniteSkewMonicOfDeg_of_monic {F L : Type*} [Field F] [Field L]
    [Algebra F L] [Fintype L] {σ : L ≃ₐ[F] L} (k : ℕ)
    {g : SkewRing σ} (hgM : IsMonic g) (hdeg : degX g = k) :
    ∃ gc ∈ allFiniteSkewMonicOfDeg L k, skewVal (effectiveFiniteField L) σ gc = g := by
  let EF := effectiveFiniteField L
  induction k generalizing g with
  | zero =>
    refine ⟨[EF.one], List.mem_singleton_self _, ?_⟩
    rw [skewVal_cons, skewVal_nil, zero_mul, add_zero, EF.val_one, OreExtension.C_one]
    exact (eq_one_of_isMonic_of_degX_eq_zero hgM hdeg).symm
  | succ k ih =>
    let q : SkewRing σ := ∑ i ∈ Finset.range (k + 1),
      OreExtension.monomial i (g.coeff (i + 1))
    have hq_coeff : ∀ i, q.coeff i = g.coeff (i + 1) := fun i => by
      rw [OreExtension.finsetSum_coeff]
      by_cases hi : i < k + 1
      · rw [Finset.sum_eq_single i]
        · simp [OreExtension.coeff_monomial]
        · intro j _ hji; simp [OreExtension.coeff_monomial, hji]
        · intro h; exact absurd (Finset.mem_range.mpr hi) h
      · rw [Finset.sum_eq_zero fun j hj => by
            have hlt := Finset.mem_range.mp hj
            simp [OreExtension.coeff_monomial, show j ≠ i by omega]]
        exact (coeff_eq_zero_of_degX_lt (by omega)).symm
    have hq_deg : degX q = k := by
      apply le_antisymm
      · rw [degX_le_iff]; intro i hi; rw [hq_coeff]
        exact coeff_eq_zero_of_degX_lt (by omega)
      · exact le_degX_of_coeff_ne_zero (by
          rw [hq_coeff, ← hdeg, coeff_degX, hgM.lcX_eq_one]; exact one_ne_zero)
    have hqM : IsMonic q := by
      rw [isMonic_iff, ← coeff_degX, hq_deg, hq_coeff, ← hdeg, coeff_degX, hgM.lcX_eq_one]
    obtain ⟨qc, hqc_mem, hqc_val⟩ := ih hqM hq_deg
    obtain ⟨c0, hc0_mem, hc0_val⟩ := effectiveFiniteField_allCodes_surj L (g.coeff 0)
    refine ⟨c0 :: qc, List.mem_flatMap.mpr ⟨qc, hqc_mem, List.mem_map.mpr ⟨c0, hc0_mem, rfl⟩⟩, ?_⟩
    ext i
    rw [skewVal_coeff]
    cases i with
    | zero => simpa [List.getD_cons_zero] using hc0_val
    | succ i =>
      rw [List.getD_cons_succ, ← skewVal_coeff (σ := σ), hqc_val, hq_coeff]

private theorem comp_allFiniteSkewMonicOfDeg (L : Type*) [Field L] [Fintype L] :
    @Computable ℕ (List (List (effectiveFiniteField L).Code))
      _ (@Primcodable.list _ (@Primcodable.list _ (effectiveFiniteField L).prim))
      (allFiniteSkewMonicOfDeg L) := by
  let _ : Primcodable (effectiveFiniteField L).Code := (effectiveFiniteField L).prim
  let step : List (List (effectiveFiniteField L).Code) →
      List (List (effectiveFiniteField L).Code) := fun acc =>
    acc.flatMap fun tail => (effectiveFiniteField_allCodes L).map fun c => c :: tail
  have hstep : Computable step :=
    computable_list_flatMap Computable.id
      (computable_list_map (Computable.const (effectiveFiniteField_allCodes L))
        (Primrec.list_cons.to_comp.comp Computable.snd
          (Computable.snd.comp Computable.fst)).to₂).to₂
  have hrec : Computable fun k : ℕ =>
      Nat.rec (motive := fun _ => List (List (effectiveFiniteField L).Code))
        [[(effectiveFiniteField L).one]] (fun _ ih => step ih) k :=
    Computable.nat_rec Computable.id (Computable.const [[(effectiveFiniteField L).one]])
      (hstep.comp (Computable.snd.comp Computable.snd)).to₂
  refine hrec.of_eq fun k => ?_
  induction k with
  | zero => rfl
  | succ k ih =>
    change step (Nat.rec (motive := fun _ => List (List (effectiveFiniteField L).Code))
      [[(effectiveFiniteField L).one]] (fun _ ih => step ih) k) =
      step (allFiniteSkewMonicOfDeg L k)
    rw [ih]

/-- Decidable irreducibility test for monic skew polynomials in `L[x; σ]` over finite `L`. -/
noncomputable def isIrredFiniteSkew {F : Type*} (L : Type*) [Field F] [Field L] [Algebra F L]
    [Fintype L] (σ : L ≃ₐ[F] L) (h : List (effectiveFiniteField L).Code) : Bool :=
  let EF := effectiveFiniteField L
  let AF := effectiveFiniteSkewAut L σ
  polyIsMonic EF h &&
  decide (0 < polyDeg EF h) &&
  (List.range (polyDeg EF h)).all fun k =>
    (k == 0) || (allFiniteSkewMonicOfDeg L k).all fun d =>
      !(polyIsZero EF (skewRdivRrem EF AF h d).2)

theorem isIrredFiniteSkew_iff {F : Type*} (L : Type*) [Field F] [Field L] [Algebra F L]
    [Fintype L] (σ : L ≃ₐ[F] L) (h : List (effectiveFiniteField L).Code) :
    isIrredFiniteSkew L σ h = true ↔
      IsMonic (skewVal (effectiveFiniteField L) σ h) ∧
        Irreducible (skewVal (effectiveFiniteField L) σ h) := by
  let EF := effectiveFiniteField L
  let AF := effectiveFiniteSkewAut L σ
  simp only [isIrredFiniteSkew, Bool.and_eq_true, polyIsMonic_iff_skew_isMonic' (σ := σ),
    decide_eq_true_eq, polyDeg_eq_skew_degX' (σ := σ), List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    polyIsZero_iff_skewVal_eq_zero' (σ := σ)]
  rw [irreducible_iff_no_proper_rightDvd]
  constructor
  · rintro ⟨⟨hM, hpos⟩, hnodiv⟩
    refine ⟨hM, hpos, fun g hg_dvd => ?_⟩
    by_cases hg0 : degX g = 0
    · exact Or.inl hg0
    · have hg_ne : g ≠ 0 := by
        intro hz
        rcases isRightDvd_iff.mp hg_dvd with ⟨q, hq⟩
        rw [hz, mul_zero] at hq; exact hM.ne_zero hq
      have hle : degX g ≤ degX (skewVal EF σ h) := by
        rcases isRightDvd_iff.mp hg_dvd with ⟨q, hq⟩
        have hq_ne : q ≠ 0 := fun hz => hM.ne_zero (by rw [hq, hz, zero_mul])
        rw [hq, degX_mul hq_ne hg_ne]; omega
      by_cases heq : degX g = degX (skewVal EF σ h)
      · exact Or.inr heq
      · exfalso
        have hlt : degX g < degX (skewVal EF σ h) := by omega
        obtain ⟨dc, hdc_mem, hdc_val⟩ := mem_allFiniteSkewMonicOfDeg_of_monic (σ := σ) (degX g)
          (isMonic_monicAssociate hg_ne) (degX_monicAssociate hg_ne)
        have hd_ne : skewVal EF σ dc ≠ 0 := by
          rw [hdc_val]; exact (isMonic_monicAssociate hg_ne).ne_zero
        have hrem_ne := (hnodiv (degX g) hlt).resolve_left hg0 dc hdc_mem
        rw [(skewRdivRrem_eq AF hd_ne).2, rrem_eq_zero_iff_isRightDvd _ hd_ne, hdc_val] at hrem_ne
        exact hrem_ne (isRightDvd_trans (isRightDvd_iff.mpr ⟨OreExtension.C (lcX g),
          (monicAssociate_mul_lcX g hg_ne).symm⟩) hg_dvd)
  · rintro ⟨hM, hpos, hno⟩
    refine ⟨⟨hM, hpos⟩, fun k hk => ?_⟩
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · right
      intro d hd hrem0
      have hd_monic : ∀ m (l : List EF.Code), l ∈ allFiniteSkewMonicOfDeg L m →
          IsMonic (skewVal EF σ l) ∧ degX (skewVal EF σ l) = m := by
        intro m
        induction m with
        | zero =>
          intro l hl
          rw [allFiniteSkewMonicOfDeg, List.mem_singleton] at hl
          subst hl
          have h1 : skewVal EF σ [EF.one] = 1 := by
            rw [skewVal_cons, skewVal_nil, zero_mul, add_zero, EF.val_one, OreExtension.C_one]
          rw [h1]; exact ⟨isMonic_one, degX_one⟩
        | succ m ihm =>
          intro l hl
          rw [allFiniteSkewMonicOfDeg, List.mem_flatMap] at hl
          rcases hl with ⟨t, ht, hc⟩
          rw [List.mem_map] at hc; rcases hc with ⟨c, _, rfl⟩
          obtain ⟨htM, htdeg⟩ := ihm t ht
          have hdeg_c : degX (skewVal EF σ (c :: t)) = m + 1 := by
            apply le_antisymm
            · rw [degX_le_iff]; intro i hi
              cases i with
              | zero => omega
              | succ i =>
                rw [skewVal_coeff, List.getD_cons_succ, ← skewVal_coeff (σ := σ)]
                exact coeff_eq_zero_of_degX_lt (by omega)
            · refine le_degX_of_coeff_ne_zero ?_
              rw [skewVal_coeff, List.getD_cons_succ, ← skewVal_coeff (σ := σ), ← htdeg,
                coeff_degX, htM.lcX_eq_one]
              exact one_ne_zero
          refine ⟨?_, hdeg_c⟩
          rw [isMonic_iff, ← coeff_degX, hdeg_c, skewVal_coeff, List.getD_cons_succ,
            ← skewVal_coeff (σ := σ), ← htdeg, coeff_degX, htM.lcX_eq_one]
      obtain ⟨hdM, hddeg⟩ := hd_monic k d hd
      rw [(skewRdivRrem_eq AF hdM.ne_zero).2, rrem_eq_zero_iff_isRightDvd _ hdM.ne_zero] at hrem0
      rcases hno (skewVal EF σ d) hrem0 with h0 | heq <;> omega

theorem comp_isIrredFiniteSkew {F : Type*} (L : Type*) [Field F] [Field L] [Algebra F L]
    [Fintype L] (σ : L ≃ₐ[F] L) :
    @Computable (List (effectiveFiniteField L).Code) Bool
      (@Primcodable.list _ (effectiveFiniteField L).prim) _ (isIrredFiniteSkew L σ) := by
  let _ : Primcodable (effectiveFiniteField L).Code := (effectiveFiniteField L).prim
  let EF := effectiveFiniteField L
  let AF := effectiveFiniteSkewAut L σ
  have hall : Computable fun h : List EF.Code =>
      (List.range (polyDeg EF h)).all fun k =>
        (k == 0) || (allFiniteSkewMonicOfDeg L k).all fun d =>
          !(polyIsZero EF (skewRdivRrem EF AF h d).2) :=
    computable_list_all
      (Primrec.list_range.to_comp.comp (comp_polyDeg EF))
      (Primrec.or.to_comp.comp
        (Primrec.beq.to_comp.comp Computable.snd (Computable.const 0))
        (computable_list_all ((comp_allFiniteSkewMonicOfDeg L).comp Computable.snd)
          (Primrec.not.to_comp.comp ((comp_polyIsZero EF).comp (Computable.snd.comp
            ((comp_skewRdivRrem AF).comp (Computable.fst.comp Computable.fst)
              Computable.snd)))).to₂)).to₂
  exact Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp (comp_polyIsMonic EF)
      (Primrec.nat_lt.decide.to_comp.comp (Computable.const 0) (comp_polyDeg EF))) hall

private noncomputable def finiteSkewFactorCheck {F : Type*} (L : Type*) [Field F] [Field L]
    [Algebra F L] [Fintype L] (σ : L ≃ₐ[F] L)
    (f : List (effectiveFiniteField L).Code)
    (hs : List (List (effectiveFiniteField L).Code)) : Bool :=
  let EF := effectiveFiniteField L
  let AF := effectiveFiniteSkewAut L σ
  cond (polyIsZero EF f) hs.isEmpty
    (hs.all (isIrredFiniteSkew L σ) &&
      polyEqb EF (polyMonicAssociate EF f) (skewProdList EF AF hs))

private theorem finiteSkewFactorCheck_dom {F : Type*} (L : Type*) [Field F] [Field L]
    [Algebra F L] [Fintype L] (σ : L ≃ₐ[F] L)
    (f : List (effectiveFiniteField L).Code) :
    ∃ hs, finiteSkewFactorCheck L σ f hs = true := by
  let EF := effectiveFiniteField L
  let AF := effectiveFiniteSkewAut L σ
  cases hz : polyIsZero EF f
  · have hne : skewVal EF σ f ≠ 0 := fun h =>
      Bool.false_ne_true (hz.symm.trans ((polyIsZero_iff_skewVal_eq_zero' (σ := σ) f).mpr h))
    have hM : IsMonic (monicAssociate (skewVal EF σ f)) := isMonic_monicAssociate hne
    obtain ⟨hs, hprod, hall⟩ := exists_monic_irreducible_factorization _ hM
    have hlift : ∀ l : List (SkewRing σ), (∀ p ∈ l, IsMonic p ∧ Irreducible p) →
        ∃ cs : List (List EF.Code), cs.map (skewVal EF σ) = l := fun l => by
      induction l with
      | nil => intro _; exact ⟨[], rfl⟩
      | cons p t ih =>
        intro hl
        obtain ⟨c, hc⟩ := skewSurj (E := EF) (σ := σ) p
        obtain ⟨ts, hts⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
        exact ⟨c :: ts, by simp [hc, hts]⟩
    obtain ⟨cs, hcs⟩ := hlift hs hall
    refine ⟨cs, ?_⟩
    unfold finiteSkewFactorCheck
    change cond (polyIsZero EF f) cs.isEmpty
      (cs.all (isIrredFiniteSkew L σ) &&
        polyEqb EF (polyMonicAssociate EF f) (skewProdList EF AF cs)) = true
    rw [hz, Bool.cond_false, Bool.and_eq_true, List.all_eq_true,
      polyEqb_iff_skewVal_eq' (σ := σ), skewVal_prodList, hcs]
    refine ⟨fun c hc => (isIrredFiniteSkew_iff L σ c).mpr
      (hall _ (hcs ▸ List.mem_map_of_mem hc)), ?_⟩
    rw [← hprod, skewVal_polyMonicAssociate hne]
  · refine ⟨[], ?_⟩
    unfold finiteSkewFactorCheck
    change cond (polyIsZero EF f) [].isEmpty _ = true
    rw [hz]; rfl

/-- Total computable complete skew factorization over any finite field `L`
(**Proposition 10.1(c)**). -/
noncomputable def effFiniteSkewFactor {F : Type*} (L : Type*) [Field F] [Field L] [Algebra F L]
    [Fintype L] (σ : L ≃ₐ[F] L) (f : List (effectiveFiniteField L).Code) :
    List (List (effectiveFiniteField L).Code) :=
  let _ : Primcodable (effectiveFiniteField L).Code := (effectiveFiniteField L).prim
  searchWitness (finiteSkewFactorCheck L σ) (finiteSkewFactorCheck_dom L σ) f

theorem effFiniteSkewFactor_spec {F : Type*} (L : Type*) [Field F] [Field L] [Algebra F L]
    [Fintype L] (σ : L ≃ₐ[F] L) {f : List (effectiveFiniteField L).Code}
    (hf : skewVal (effectiveFiniteField L) σ f ≠ 0) :
    (∀ h ∈ effFiniteSkewFactor L σ f,
      IsMonic (skewVal (effectiveFiniteField L) σ h) ∧
        Irreducible (skewVal (effectiveFiniteField L) σ h)) ∧
    ((effFiniteSkewFactor L σ f).map (skewVal (effectiveFiniteField L) σ)).prod =
      monicAssociate (skewVal (effectiveFiniteField L) σ f) := by
  let _ : Primcodable (effectiveFiniteField L).Code := (effectiveFiniteField L).prim
  let EF := effectiveFiniteField L
  let AF := effectiveFiniteSkewAut L σ
  have hsp := searchWitness_spec (finiteSkewFactorCheck L σ) (finiteSkewFactorCheck_dom L σ) f
  have hz : polyIsZero EF f = false :=
    Bool.eq_false_iff.mpr fun h => hf ((polyIsZero_iff_skewVal_eq_zero' (σ := σ) f).mp h)
  unfold finiteSkewFactorCheck at hsp
  change cond (polyIsZero EF f) (effFiniteSkewFactor L σ f).isEmpty
    ((effFiniteSkewFactor L σ f).all (isIrredFiniteSkew L σ) &&
      polyEqb EF (polyMonicAssociate EF f) (skewProdList EF AF (effFiniteSkewFactor L σ f))) =
      true at hsp
  rw [hz, Bool.cond_false, Bool.and_eq_true, List.all_eq_true,
    polyEqb_iff_skewVal_eq' (σ := σ), skewVal_prodList] at hsp
  refine ⟨fun h hh => (isIrredFiniteSkew_iff L σ h).mp (hsp.1 h hh), ?_⟩
  rw [← hsp.2, skewVal_polyMonicAssociate hf]

theorem comp_effFiniteSkewFactor {F : Type*} (L : Type*) [Field F] [Field L] [Algebra F L]
    [Fintype L] (σ : L ≃ₐ[F] L) :
    @Computable (List (effectiveFiniteField L).Code) (List (List (effectiveFiniteField L).Code))
      (@Primcodable.list _ (effectiveFiniteField L).prim)
      (@Primcodable.list _ (@Primcodable.list _ (effectiveFiniteField L).prim))
      (effFiniteSkewFactor L σ) := by
  let _ : Primcodable (effectiveFiniteField L).Code := (effectiveFiniteField L).prim
  let EF := effectiveFiniteField L
  let AF := effectiveFiniteSkewAut L σ
  have hisEmpty : Computable fun l : List (List EF.Code) => l.isEmpty :=
    (Primrec.eq.decide.to_comp.comp Primrec.list_length.to_comp (Computable.const 0)).of_eq
      fun l => by cases l <;> rfl
  refine computable_searchWitness ?_
  exact Computable.cond ((comp_polyIsZero EF).comp Computable.fst)
    (hisEmpty.comp Computable.snd)
    (Primrec.and.to_comp.comp
      (computable_list_all Computable.snd ((comp_isIrredFiniteSkew L σ).comp Computable.snd).to₂)
      ((comp_polyEqb EF).comp ((comp_polyMonicAssociate EF).comp Computable.fst)
        ((comp_skewProdList AF).comp Computable.snd)))

/-! ### Ordered Modular Recombination -/

/-- Insert an element at every position of a list. -/
def insertEverywhere {α : Type*} (a : α) (l : List α) : List (List α) :=
  (List.range (l.length + 1)).map fun i => l.take i ++ a :: l.drop i

/-- All permutations of a list. -/
def listPerms {α : Type*} (l : List α) : List (List α) :=
  l.foldr (fun a acc => acc.flatMap (insertEverywhere a)) [[]]

/-- All ordered sublists (permutations of sublists) of a list. -/
def orderedSublists {α : Type*} (l : List α) : List (List α) :=
  (listSublists l).flatMap listPerms

private theorem comp_insertEverywhere {α : Type} [Primcodable α] :
    Computable₂ (@insertEverywhere α) :=
  computable_list_map
    (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp
      (Primrec.list_length.to_comp.comp Computable.snd)))
    (Primrec.list_append.to_comp.comp
      (computable_list_take.comp Computable.snd (Computable.snd.comp Computable.fst))
      (Primrec.list_cons.to_comp.comp (Computable.fst.comp Computable.fst)
        (computable_list_drop.comp Computable.snd (Computable.snd.comp Computable.fst)))).to₂

private theorem comp_listPerms {α : Type} [Primcodable α] :
    Computable (@listPerms α) :=
  computable_list_foldr Computable.id (Computable.const [[]])
    (computable_list_flatMap (Computable.snd.comp Computable.snd)
      (comp_insertEverywhere.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
        Computable.snd).to₂).to₂

theorem comp_orderedSublists {α : Type} [Primcodable α] :
    Computable (@orderedSublists α) :=
  computable_list_flatMap comp_listSublists (comp_listPerms.comp Computable.snd).to₂

/-- Computable modular recombination (**Proposition 10.1(c)**): forms all ordered products of
subcollections of modular factors `fs` having exact degree `e` that right-divide `bar_g`. -/
noncomputable def effModularRecombine {F : Type*} (L : Type*) [Field F] [Field L] [Algebra F L]
    [Fintype L] (σ : L ≃ₐ[F] L) (bar_g : List (effectiveFiniteField L).Code) (e : ℕ)
    (fs : List (List (effectiveFiniteField L).Code)) :
    List (List (effectiveFiniteField L).Code) :=
  let EF := effectiveFiniteField L
  let AF := effectiveFiniteSkewAut L σ
  ((orderedSublists fs).map (skewProdList EF AF)).filter fun h =>
    effCertifySkewFactor EF AF e bar_g h

theorem effModularRecombine_sound {F : Type*} (L : Type*) [Field F] [Field L] [Algebra F L]
    [Fintype L] (σ : L ≃ₐ[F] L) (bar_g : List (effectiveFiniteField L).Code) (e : ℕ)
    (fs : List (List (effectiveFiniteField L).Code))
    {h : List (effectiveFiniteField L).Code}
    (hh : h ∈ effModularRecombine L σ bar_g e fs) :
    IsMonic (skewVal (effectiveFiniteField L) σ h) ∧
      degX (skewVal (effectiveFiniteField L) σ h) = e ∧
      IsRightDvd (skewVal (effectiveFiniteField L) σ h)
        (skewVal (effectiveFiniteField L) σ bar_g) := by
  rw [effModularRecombine, List.mem_filter] at hh
  exact (effCertifySkewFactor_iff (effectiveFiniteField L) (effectiveFiniteSkewAut L σ)
    e bar_g h).mp hh.2

theorem comp_effModularRecombine {F : Type*} (L : Type*) [Field F] [Field L] [Algebra F L]
    [Fintype L] (σ : L ≃ₐ[F] L) :
    @Computable
      (List (effectiveFiniteField L).Code × ℕ × List (List (effectiveFiniteField L).Code))
      (List (List (effectiveFiniteField L).Code))
      (@Primcodable.prod _ _ (@Primcodable.list _ (effectiveFiniteField L).prim)
        (@Primcodable.prod _ _ _
          (@Primcodable.list _ (@Primcodable.list _ (effectiveFiniteField L).prim))))
      (@Primcodable.list _ (@Primcodable.list _ (effectiveFiniteField L).prim))
      (fun t => effModularRecombine L σ t.1 t.2.1 t.2.2) := by
  let _ : Primcodable (effectiveFiniteField L).Code := (effectiveFiniteField L).prim
  let EF := effectiveFiniteField L
  let AF := effectiveFiniteSkewAut L σ
  let α := List EF.Code × ℕ × List (List EF.Code)
  have hprods : Computable fun t : α => (orderedSublists t.2.2).map (skewProdList EF AF) :=
    computable_list_map (comp_orderedSublists.comp (Computable.snd.comp Computable.snd))
      ((comp_skewProdList AF).comp Computable.snd).to₂
  exact computable_list_filter hprods
    ((comp_effCertifySkewFactor EF AF).comp (Computable.pair
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd))).to₂

end EffectiveFiniteSkewSection

end Papers.arxiv_2607_02751
