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

public import PaperLib.FieldTheory.RatFunc.FractionDegree
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Equiv
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Splitting.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
public import TauCeti.FieldTheory.RatFunc.Mobius

/-!
# Projective Line Evaluation, Rational Places, and Splitting Bridge

This module establishes the foundational correspondence for `arXiv:2605.11465v2` between:
- evaluation of a rational function `h ∈ K(X)` on `Option K ≃ ℙ¹(K)`,
- degree-1 places `placeP1 K : Option K → TauCeti.Place K (RatFunc K)`, and
- totally split rational places in `K(X) / K(h)` (Proposition `\ref{split com}`), plus
  Möbius covariance of rational evaluation, degree, and non-equivalence to polynomials.
-/

public section

open scoped Polynomial IntermediateField

namespace Papers.arxiv_2605_11465

section Degree

variable {K : Type*} [Field K]

/-- The degree `max (deg f) (deg g)` of a reduced rational function `h = f / g ∈ K(X)`. -/
noncomputable def ratDeg (h : RatFunc K) : ℕ :=
  max h.num.natDegree h.denom.natDegree

lemma ratDeg_def (h : RatFunc K) :
    ratDeg h = max h.num.natDegree h.denom.natDegree := by rfl

lemma ratDeg_eq_max_natDegree_of_isCoprime {f g : K[X]} (hcop : IsCoprime f g)
    (hg : g ≠ 0) :
    ratDeg (algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g) =
      max f.natDegree g.natDegree := by
  rw [ratDeg_def, RatFunc.natDegree_num_div_of_isCoprime hcop hg,
    RatFunc.natDegree_denom_div_of_isCoprime hcop hg]

lemma ratDeg_eq_zero_iff {h : RatFunc K} :
    ratDeg h = 0 ↔ ∃ c : K, h = RatFunc.C c := by
  rw [ratDeg_def, Nat.max_eq_zero_iff, RatFunc.eq_C_iff]

lemma ratDeg_pos_iff_ne_C {h : RatFunc K} :
    0 < ratDeg h ↔ ¬ ∃ c : K, h = RatFunc.C c := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, ratDeg_eq_zero_iff]

lemma transcendental_of_ratDeg_pos {h : RatFunc K} (hpos : 0 < ratDeg h) :
    Transcendental K h :=
  RatFunc.transcendental_of_ne_C h (ratDeg_pos_iff_ne_C.mp hpos)

lemma finrank_adjoin_eq_ratDeg {h : RatFunc K} :
    Module.finrank K⟮h⟯ (RatFunc K) = ratDeg h := by
  simpa [ratDeg_def, RatFunc.adjoin_X] using RatFunc.finrank_eq_max_natDegree h

lemma ratDeg_inv {h : RatFunc K} (hh : h ≠ 0) :
    ratDeg h⁻¹ = ratDeg h := by
  by_cases hC : ∃ c : K, h = RatFunc.C c
  · obtain ⟨c, rfl⟩ := hC
    have hc : c ≠ 0 := by
      rintro rfl
      exact hh (RingHom.map_zero _)
    rw [ratDeg_eq_zero_iff.mpr ⟨c, rfl⟩, ← map_inv₀ RatFunc.C c,
      ratDeg_eq_zero_iff.mpr ⟨c⁻¹, rfl⟩]
  · have hadj : K⟮h⁻¹⟯ = K⟮h⟯ := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_simple_le_iff]
        exact inv_mem (IntermediateField.mem_adjoin_simple_self K h)
      · rw [IntermediateField.adjoin_simple_le_iff]
        simpa using inv_mem (IntermediateField.mem_adjoin_simple_self K h⁻¹)
    rw [← finrank_adjoin_eq_ratDeg (h := h⁻¹), hadj, finrank_adjoin_eq_ratDeg]

end Degree

section PlaceP1

variable (K : Type*) [Field K]

/-- Canonical identification of `ℙ¹(K) ≃ Option K` (`none` = `∞`, `some a` = `Pₐ`) with the
rational places of `K(X)`. -/
noncomputable def placeP1 : Option K → TauCeti.Place K (RatFunc K) :=
  fun a ↦ (TauCeti.Place.ratFuncDegreeOneEquiv K a).1

lemma placeP1_def (a : Option K) :
    placeP1 K a = (TauCeti.Place.ratFuncDegreeOneEquiv K a).1 := by rfl

@[simp]
lemma placeP1_none :
    placeP1 K none = TauCeti.Place.infty K :=
  TauCeti.Place.ratFuncDegreeOneEquiv_none K

@[simp]
lemma placeP1_some (a : K) :
    placeP1 K (some a) =
      TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a) :=
  TauCeti.Place.ratFuncDegreeOneEquiv_some K a

lemma placeP1_injective : Function.Injective (placeP1 K) := by
  intro a b hab
  exact (TauCeti.Place.ratFuncDegreeOneEquiv K).injective (Subtype.ext hab)

@[simp]
lemma placeP1_degree (a : Option K) : (placeP1 K a).degree = 1 :=
  (TauCeti.Place.ratFuncDegreeOneEquiv K a).2

lemma eq_placeP1_iff_degree_eq_one (P : TauCeti.Place K (RatFunc K)) :
    (∃ a : Option K, P = placeP1 K a) ↔ P.degree = 1 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact placeP1_degree K a
  · intro hP
    refine ⟨(TauCeti.Place.ratFuncDegreeOneEquiv K).symm ⟨P, hP⟩, ?_⟩
    have h := congrArg Subtype.val
      ((TauCeti.Place.ratFuncDegreeOneEquiv K).apply_symm_apply ⟨P, hP⟩).symm
    exact h

lemma card_degree_one_places [Fintype K] :
    Nat.card {P : TauCeti.Place K (RatFunc K) // P.degree = 1} = Fintype.card K + 1 := by
  classical
  have heq := Nat.card_congr (TauCeti.Place.ratFuncDegreeOneEquiv K).symm
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_option]

end PlaceP1

section RatEval

variable {K : Type*} [Field K]

/-- Evaluation of `h ∈ K(X)` as a map `Option K → Option K` on `ℙ¹(K)`. -/
noncomputable def ratEval [DecidableEq K] (h : RatFunc K) : Option K → Option K
  | some x =>
      if h.denom.eval x = 0 then none
      else some (h.num.eval x / h.denom.eval x)
  | none =>
      if h.denom.natDegree < h.num.natDegree then none
      else if h.num.natDegree < h.denom.natDegree then some 0
      else some (h.num.leadingCoeff / h.denom.leadingCoeff)

lemma ratEval_some [DecidableEq K] (h : RatFunc K) (x : K) :
    ratEval h (some x) =
      if h.denom.eval x = 0 then none
      else some (h.num.eval x / h.denom.eval x) := by rfl

lemma ratEval_none [DecidableEq K] (h : RatFunc K) :
    ratEval h none =
      if h.denom.natDegree < h.num.natDegree then none
      else if h.num.natDegree < h.denom.natDegree then some 0
      else some (h.num.leadingCoeff / h.denom.leadingCoeff) := by rfl

private lemma dvd_X_sub_C_iff_eval {p : K[X]} {x : K} :
    Polynomial.X - Polynomial.C x ∣ p ↔ p.eval x = 0 :=
  Polynomial.dvd_iff_isRoot

private lemma valuation_lt_one_iff_ord_pos_or_zero {F : Type*} [Field F] [Algebra K F]
    {P : TauCeti.Place K F} {z : F} :
    P.valuation z < 1 ↔ z = 0 ∨ 0 < P.ord z := by
  by_cases hz : z = 0
  · subst hz
    simp
  · simp [hz, TauCeti.Place.valuation_lt_one_iff_ord_pos P hz]

private lemma one_lt_valuation_iff_ord_neg {F : Type*} [Field F] [Algebra K F]
    {P : TauCeti.Place K F} {z : F} :
    1 < P.valuation z ↔ P.ord z < 0 := by
  by_cases hz : z = 0
  · subst hz
    simp
  · constructor
    · intro h
      have hne : P.valuation z⁻¹ < 1 := by
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ h
      have hpos : 0 < P.ord z⁻¹ :=
        (TauCeti.Place.valuation_lt_one_iff_ord_pos P (inv_ne_zero hz)).mp hne
      simpa using hpos
    · intro h
      have hpos : 0 < P.ord z⁻¹ := by simpa using h
      have hlt : P.valuation z⁻¹ < 1 :=
        (TauCeti.Place.valuation_lt_one_iff_ord_pos P (inv_ne_zero hz)).mpr hpos
      rw [map_inv₀] at hlt
      have hposv : 0 < P.valuation z :=
        zero_lt_iff.mpr (by simpa [Valuation.zero_iff] using hz)
      exact lt_of_not_ge fun hle1 ↦ not_le_of_gt hlt (one_le_inv_iff₀.mpr ⟨hposv, hle1⟩)

private lemma intDegree_eq_sub_natDegree {h : RatFunc K} :
    h.intDegree = (h.num.natDegree : ℤ) - h.denom.natDegree := by
  rfl

private lemma C_ne_zero_of {c : K} (hc : c ≠ 0) : (RatFunc.C c : RatFunc K) ≠ 0 := by
  intro h0
  exact hc (RatFunc.C_injective (by simpa using h0))

lemma ratEval_eq_none_iff [DecidableEq K] (h : RatFunc K) (a : Option K) :
    ratEval h a = none ↔ 1 < (placeP1 K a).valuation h := by
  cases a with
  | some x =>
      rw [ratEval_some, placeP1_some, one_lt_valuation_iff_ord_neg,
        TauCeti.Place.ord_adicOfIrreducible_neg_iff]
      simp [dvd_X_sub_C_iff_eval]
  | none =>
      rw [ratEval_none, placeP1_none]
      by_cases hh : h = 0
      · subst hh
        simp
      · by_cases hlt : h.denom.natDegree < h.num.natDegree
        · have hint : 0 < h.intDegree := by
            rw [intDegree_eq_sub_natDegree]
            omega
          simp [hlt, TauCeti.Place.valuation_infty_apply hh, hint]
        · have hle : h.intDegree ≤ 0 := by
            rw [intDegree_eq_sub_natDegree]
            omega
          have hval_le : (TauCeti.Place.infty K).valuation h ≤ 1 := by
            rw [TauCeti.Place.valuation_infty_apply hh, ← WithZero.exp_zero, WithZero.exp_le_exp]
            exact hle
          by_cases hlt2 : h.num.natDegree < h.denom.natDegree
          · simp [hlt, hlt2, not_lt.mpr hval_le]
          · simp [hlt, hlt2, not_lt.mpr hval_le]

lemma ratEval_eq_some_iff [DecidableEq K] (h : RatFunc K) (a : Option K) (b : K) :
    ratEval h a = some b ↔ (placeP1 K a).valuation (h - RatFunc.C b) < 1 := by
  cases a with
  | some x =>
      rw [ratEval_some, placeP1_some]
      have hsub : h - RatFunc.C b =
          algebraMap K[X] (RatFunc K) (h.num - Polynomial.C b * h.denom) /
            algebraMap K[X] (RatFunc K) h.denom := by
        calc
          h - RatFunc.C b
              = algebraMap K[X] (RatFunc K) h.num / algebraMap K[X] (RatFunc K) h.denom -
                  RatFunc.C b := by rw [RatFunc.num_div_denom]
          _ = (algebraMap K[X] (RatFunc K) h.num -
                RatFunc.C b * algebraMap K[X] (RatFunc K) h.denom) /
                  algebraMap K[X] (RatFunc K) h.denom := by
                rw [sub_div, mul_div_cancel_right₀ _
                  (RatFunc.algebraMap_ne_zero h.denom_ne_zero)]
          _ = _ := by rw [map_sub, map_mul, RatFunc.algebraMap_C]
      have hirr := Polynomial.irreducible_X_sub_C x
      have hcop : IsCoprime h.num h.denom := RatFunc.isCoprime_num_denom h
      have hcop_sub : IsCoprime (h.num - Polynomial.C b * h.denom) h.denom := by
        obtain ⟨u, v, huv⟩ := hcop
        exact ⟨u, v + u * Polynomial.C b, by linear_combination huv⟩
      by_cases hx : h.denom.eval x = 0
      · simp only [hx, ↓reduceIte, reduceCtorEq, false_iff, not_lt]
        have hdvd : Polynomial.X - Polynomial.C x ∣ h.denom := dvd_X_sub_C_iff_eval.mpr hx
        have hneg : (TauCeti.Place.adicOfIrreducible hirr).ord (h - RatFunc.C b) < 0 := by
          rw [TauCeti.Place.ord_adicOfIrreducible_neg_iff]
          have hden_eq := RatFunc.denom_div_eq_of_isCoprime hcop_sub h.denom_ne_zero
          rw [← hsub] at hden_eq
          rw [hden_eq]
          exact dvd_mul_of_dvd_right hdvd _
        have hlt1 : 1 < (TauCeti.Place.adicOfIrreducible hirr).valuation (h - RatFunc.C b) :=
          one_lt_valuation_iff_ord_neg.mpr hneg
        exact hlt1.le
      · simp only [hx, ↓reduceIte, Option.some.injEq]
        rw [valuation_lt_one_iff_ord_pos_or_zero]
        constructor
        · rintro rfl
          by_cases h0 : h - RatFunc.C (h.num.eval x / h.denom.eval x) = 0
          · exact Or.inl h0
          · refine Or.inr ?_
            rw [TauCeti.Place.ord_adicOfIrreducible_pos_iff _ h0]
            have hcop_sub' : IsCoprime
                (h.num - Polynomial.C (h.num.eval x / h.denom.eval x) * h.denom) h.denom := by
              obtain ⟨u, v, huv⟩ := hcop
              exact ⟨u, v + u * Polynomial.C (h.num.eval x / h.denom.eval x),
                by linear_combination huv⟩
            have hnum_eq := RatFunc.num_div_eq_of_isCoprime hcop_sub' h.denom_ne_zero
            have hsub' : h - RatFunc.C (h.num.eval x / h.denom.eval x) =
                algebraMap K[X] (RatFunc K)
                  (h.num - Polynomial.C (h.num.eval x / h.denom.eval x) * h.denom) /
                  algebraMap K[X] (RatFunc K) h.denom := by
              calc
                h - RatFunc.C (h.num.eval x / h.denom.eval x)
                    = algebraMap K[X] (RatFunc K) h.num /
                        algebraMap K[X] (RatFunc K) h.denom -
                          RatFunc.C (h.num.eval x / h.denom.eval x) := by
                        rw [RatFunc.num_div_denom]
                _ = (algebraMap K[X] (RatFunc K) h.num -
                      RatFunc.C (h.num.eval x / h.denom.eval x) *
                        algebraMap K[X] (RatFunc K) h.denom) /
                        algebraMap K[X] (RatFunc K) h.denom := by
                      rw [sub_div, mul_div_cancel_right₀ _
                        (RatFunc.algebraMap_ne_zero h.denom_ne_zero)]
                _ = _ := by rw [map_sub, map_mul, RatFunc.algebraMap_C]
            rw [← hsub'] at hnum_eq
            rw [hnum_eq]
            refine dvd_mul_of_dvd_right (dvd_X_sub_C_iff_eval.mpr ?_) _
            simp [div_mul_cancel₀ _ hx]
        · intro hcond
          rcases hcond with h0 | hpos
          · have hc : algebraMap K[X] (RatFunc K) h.num /
                algebraMap K[X] (RatFunc K) h.denom = RatFunc.C b := by
              rw [RatFunc.num_div_denom, sub_eq_zero.mp h0]
            have hd0 : algebraMap K[X] (RatFunc K) h.denom ≠ 0 :=
              RatFunc.algebraMap_ne_zero h.denom_ne_zero
            rw [div_eq_iff hd0] at hc
            have heq : h.num = Polynomial.C b * h.denom := by
              apply RatFunc.algebraMap_injective K
              simpa [map_mul, RatFunc.algebraMap_C] using hc
            have hev := congrArg (Polynomial.eval x) heq
            simp only [Polynomial.eval_mul, Polynomial.eval_C] at hev
            exact (div_eq_iff hx).mpr hev
          · have hne0 : h - RatFunc.C b ≠ 0 := by
              intro h0
              rw [h0] at hpos
              simp at hpos
            rw [TauCeti.Place.ord_adicOfIrreducible_pos_iff _ hne0] at hpos
            have hnum_eq := RatFunc.num_div_eq_of_isCoprime hcop_sub h.denom_ne_zero
            rw [← hsub] at hnum_eq
            rw [hnum_eq] at hpos
            have hlc_ne : h.denom.leadingCoeff⁻¹ ≠ 0 :=
              inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr h.denom_ne_zero)
            have hdvd : Polynomial.X - Polynomial.C x ∣ h.num - Polynomial.C b * h.denom :=
              (Polynomial.dvd_C_mul hlc_ne).mp hpos
            have hev := dvd_X_sub_C_iff_eval.mp hdvd
            simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
              sub_eq_zero] at hev
            exact (div_eq_iff hx).mpr hev
  | none =>
      rw [ratEval_none, placeP1_none]
      by_cases hlt1 : h.denom.natDegree < h.num.natDegree
      · simp only [hlt1, ↓reduceIte, reduceCtorEq, false_iff, not_lt]
        have hh : h ≠ 0 := by
          intro h0
          rw [h0] at hlt1
          simp at hlt1
        have hint : 0 < h.intDegree := by
          rw [intDegree_eq_sub_natDegree]
          omega
        have hv : 1 < (TauCeti.Place.infty K).valuation h := by
          rw [TauCeti.Place.valuation_infty_apply hh]
          exact WithZero.exp_lt_exp.mpr hint
        have hvC : (TauCeti.Place.infty K).valuation (RatFunc.C b) ≤ 1 := by
          by_cases hb : b = 0
          · subst hb
            simp
          · have hCb : (RatFunc.C b : RatFunc K) ≠ 0 := C_ne_zero_of hb
            rw [TauCeti.Place.valuation_infty_apply hCb, RatFunc.intDegree_C]
            simp
        have hltC : (TauCeti.Place.infty K).valuation (RatFunc.C b) <
            (TauCeti.Place.infty K).valuation h := hvC.trans_lt hv
        have heq : (TauCeti.Place.infty K).valuation (h - RatFunc.C b) =
            (TauCeti.Place.infty K).valuation h := by
          rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ (by simpa using hltC)]
        rw [heq]
        exact hv.le
      · simp only [hlt1, ↓reduceIte]
        by_cases hlt2 : h.num.natDegree < h.denom.natDegree
        · simp only [hlt2, ↓reduceIte, Option.some.injEq]
          by_cases hh : h = 0
          · subst hh
            simp at hlt2
          · have hint : h.intDegree < 0 := by
              rw [intDegree_eq_sub_natDegree]
              omega
            have hv0 : (TauCeti.Place.infty K).valuation h < 1 :=
              (TauCeti.Place.valuation_infty_lt_one_iff hh).mpr hint
            constructor
            · rintro rfl
              simpa using hv0
            · intro hsub
              have hv0' : (TauCeti.Place.infty K).valuation (h - algebraMap K (RatFunc K) 0) < 1 :=
                by simpa using hv0
              have hsub' : (TauCeti.Place.infty K).valuation (h - algebraMap K (RatFunc K) b) < 1 :=
                by simpa [RatFunc.algebraMap_eq_C] using hsub
              exact TauCeti.Place.eq_of_valuation_sub_lt_one
                (TauCeti.Place.infty K) hv0' hsub'
        · have hdeg_eq : h.num.natDegree = h.denom.natDegree := by omega
          simp only [hlt2, ↓reduceIte, Option.some.injEq]
          by_cases hh : h = 0
          · subst hh
            simp only [RatFunc.num_zero, Polynomial.leadingCoeff_zero, RatFunc.denom_zero,
              Polynomial.leadingCoeff_one, div_one, zero_sub, Valuation.map_neg]
            constructor
            · rintro rfl
              simp
            · intro hlt
              by_contra hb0
              have hCb : (RatFunc.C b : RatFunc K) ≠ 0 := C_ne_zero_of (Ne.symm hb0)
              rw [TauCeti.Place.valuation_infty_apply hCb, RatFunc.intDegree_C] at hlt
              simp at hlt
          · have hint : h.intDegree = 0 := by
              rw [intDegree_eq_sub_natDegree, hdeg_eq, sub_self]
            have hv_lc : (TauCeti.Place.infty K).valuation
                (h - RatFunc.C (h.num.leadingCoeff / h.denom.leadingCoeff)) < 1 := by
              simpa [RatFunc.algebraMap_eq_C] using
                TauCeti.Place.valuation_infty_sub_leadingCoeff_div_lt_one hint
            constructor
            · rintro rfl
              exact hv_lc
            · intro hsub
              exact TauCeti.Place.eq_of_valuation_sub_lt_one (TauCeti.Place.infty K)
                (by simpa [RatFunc.algebraMap_eq_C] using hv_lc)
                (by simpa [RatFunc.algebraMap_eq_C] using hsub)

lemma ratEval_of_div_some [DecidableEq K] {f g : K[X]} (hcop : IsCoprime f g) (hg : g ≠ 0)
    (x : K) :
    ratEval (algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g) (some x) =
      if g.eval x = 0 then none else some (f.eval x / g.eval x) := by
  have hnum := RatFunc.num_div_eq_of_isCoprime hcop hg
  have hden := RatFunc.denom_div_eq_of_isCoprime hcop hg
  have hlc : g.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg)
  rw [ratEval_some, hnum, hden]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero, hlc, false_or]
  split_ifs with hgx
  · rfl
  · rw [mul_div_mul_left _ _ hlc]

lemma ratEval_of_div_none [DecidableEq K] {f g : K[X]} (hcop : IsCoprime f g) (hg : g ≠ 0) :
    ratEval (algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g) none =
      if g.natDegree < f.natDegree then none
      else if f.natDegree < g.natDegree then some 0
      else some (f.leadingCoeff / g.leadingCoeff) := by
  have hnum := RatFunc.num_div_eq_of_isCoprime hcop hg
  have hden := RatFunc.denom_div_eq_of_isCoprime hcop hg
  have hndeg := RatFunc.natDegree_num_div_of_isCoprime hcop hg
  have hddeg := RatFunc.natDegree_denom_div_of_isCoprime hcop hg
  have hlc : g.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg)
  rw [ratEval_none, hndeg, hddeg]
  split_ifs with h1 h2
  · rfl
  · rfl
  · rw [hnum, hden, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, mul_div_mul_left _ _ hlc]

@[simp]
lemma ratEval_X [DecidableEq K] (a : Option K) : ratEval (RatFunc.X : RatFunc K) a = a := by
  cases a with
  | none =>
      rw [ratEval_none]
      simp
  | some x =>
      rw [ratEval_some]
      simp

@[simp]
lemma ratEval_C [DecidableEq K] (c : K) (a : Option K) : ratEval (RatFunc.C c) a = some c := by
  rw [ratEval_eq_some_iff, sub_self, Valuation.map_zero]
  exact zero_lt_one

/-- Inversion on `Option K ≃ ℙ¹(K)`: swaps `none` (`∞`) and `some 0` (`0`), and inverts nonzero
elements. -/
def optionInv [DecidableEq K] (x : Option K) : Option K :=
  match x with
  | none => some 0
  | some c => if c = 0 then none else some c⁻¹

@[simp]
lemma optionInv_none [DecidableEq K] : optionInv (K := K) none = some 0 := by rfl

@[simp]
lemma optionInv_some_zero [DecidableEq K] : optionInv (some (0 : K)) = none := by
  change (if (0 : K) = 0 then none else some (0 : K)⁻¹) = none
  simp

lemma optionInv_some_ne_zero [DecidableEq K] {c : K} (hc : c ≠ 0) :
    optionInv (some c) = some c⁻¹ := by
  change (if c = 0 then none else some c⁻¹) = some c⁻¹
  simp [hc]

lemma optionInv_involutive [DecidableEq K] : Function.Involutive (optionInv (K := K)) := by
  intro x
  cases x with
  | none => simp
  | some c =>
      by_cases hc : c = 0
      · subst hc
        simp
      · rw [optionInv_some_ne_zero hc, optionInv_some_ne_zero (inv_ne_zero hc), inv_inv]

lemma ratEval_inv [DecidableEq K] {h : RatFunc K} (hh : h ≠ 0) (a : Option K) :
    ratEval h⁻¹ a = optionInv (ratEval h a) := by
  cases ha : ratEval h a with
  | none =>
      have hv : 1 < (placeP1 K a).valuation h := (ratEval_eq_none_iff h a).mp ha
      have hv0 : (placeP1 K a).valuation h⁻¹ < 1 := by
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ hv
      simp only [optionInv_none]
      exact (ratEval_eq_some_iff h⁻¹ a 0).mpr (by simpa using hv0)
  | some c =>
      have hvc : (placeP1 K a).valuation (h - RatFunc.C c) < 1 :=
        (ratEval_eq_some_iff h a c).mp ha
      by_cases hc : c = 0
      · subst hc
        have hv : (placeP1 K a).valuation h < 1 := by simpa using hvc
        have hpos : 0 < (placeP1 K a).valuation h :=
          zero_lt_iff.mpr (by simpa [Valuation.zero_iff] using hh)
        have hvinv : 1 < (placeP1 K a).valuation h⁻¹ := by
          rw [map_inv₀]
          exact (one_lt_inv₀ hpos).mpr hv
        simp only [optionInv_some_zero]
        exact (ratEval_eq_none_iff h⁻¹ a).mpr hvinv
      · have hvc1 : (placeP1 K a).valuation h = 1 := by
          have hvC : (placeP1 K a).valuation (RatFunc.C c) = 1 := by
            have := TauCeti.Place.valuation_eq_one_of_isAlgebraic (placeP1 K a)
              (isAlgebraic_algebraMap c) (C_ne_zero_of hc)
            simpa [RatFunc.algebraMap_eq_C] using this
          have hlt : (placeP1 K a).valuation (h - RatFunc.C c) <
              (placeP1 K a).valuation (RatFunc.C c) := by
            simpa [hvC] using hvc
          have hsub : h = RatFunc.C c + (h - RatFunc.C c) := by ring
          rw [hsub, Valuation.map_add_eq_of_lt_left _ hlt, hvC]
        have hsub_inv : h⁻¹ - RatFunc.C c⁻¹ =
            -(h - RatFunc.C c) * h⁻¹ * RatFunc.C c⁻¹ := by
          have hc0 : (RatFunc.C c : RatFunc K) ≠ 0 := C_ne_zero_of hc
          have hCc : (RatFunc.C c⁻¹ : RatFunc K) = (RatFunc.C c)⁻¹ := map_inv₀ RatFunc.C c
          rw [hCc]
          field_simp [hh, hc0]
          ring
        have hv_sub_inv : (placeP1 K a).valuation (h⁻¹ - RatFunc.C c⁻¹) < 1 := by
          have hvCinv : (placeP1 K a).valuation (RatFunc.C c⁻¹) = 1 := by
            have := TauCeti.Place.valuation_eq_one_of_isAlgebraic (placeP1 K a)
              (isAlgebraic_algebraMap c⁻¹) (C_ne_zero_of (inv_ne_zero hc))
            simpa [RatFunc.algebraMap_eq_C] using this
          rw [hsub_inv, map_mul, map_mul, Valuation.map_neg, map_inv₀, hvc1, hvCinv, inv_one,
            mul_one, mul_one]
          exact hvc
        rw [optionInv_some_ne_zero hc]
        exact (ratEval_eq_some_iff h⁻¹ a c⁻¹).mpr hv_sub_inv

lemma smul_placeP1_eq_placeP1_ratEval [DecidableEq K] (σ : RatFunc K ≃ₐ[K] RatFunc K)
    (a : Option K) :
    σ.symm • placeP1 K a = placeP1 K (ratEval (σ RatFunc.X) a) := by
  have hdeg : (σ.symm • placeP1 K a).degree = 1 := by
    rw [TauCeti.Place.degree_smul, placeP1_degree]
  cases ha : ratEval (σ RatFunc.X) a with
  | none =>
      have hv : 1 < (placeP1 K a).valuation (σ RatFunc.X) :=
        (ratEval_eq_none_iff _ a).mp ha
      have hvsym : 1 < (σ.symm • placeP1 K a).valuation RatFunc.X := by
        simpa [TauCeti.Place.valuation_smul] using hv
      rw [placeP1_none]
      exact (TauCeti.Place.one_lt_valuation_X_iff_eq_infty (k := K)).mp hvsym
  | some b =>
      have hv : (placeP1 K a).valuation (σ RatFunc.X - RatFunc.C b) < 1 :=
        (ratEval_eq_some_iff _ a b).mp ha
      have hv' : (placeP1 K a).valuation (σ RatFunc.X - σ (RatFunc.C b)) < 1 := by
        have hCb : σ (RatFunc.C b) = RatFunc.C b := by
          rw [← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
        simpa [hCb] using hv
      have hvsym : (σ.symm • placeP1 K a).valuation (RatFunc.X - RatFunc.C b) < 1 := by
        simpa [TauCeti.Place.valuation_smul, map_sub] using hv'
      obtain ⟨c, hc⟩ := (eq_placeP1_iff_degree_eq_one K _).mpr hdeg
      rw [hc] at hvsym ⊢
      have heval : ratEval (RatFunc.X : RatFunc K) c = some b :=
        (ratEval_eq_some_iff _ c b).mpr hvsym
      rw [ratEval_X] at heval
      rw [heval]

lemma ratEval_algEquiv [DecidableEq K] (σ : RatFunc K ≃ₐ[K] RatFunc K)
    (h : RatFunc K) (a : Option K) :
    ratEval (σ h) a = ratEval h (ratEval (σ RatFunc.X) a) := by
  set y := ratEval (σ RatFunc.X) a
  have hsmul : placeP1 K y = σ.symm • placeP1 K a :=
    (smul_placeP1_eq_placeP1_ratEval σ a).symm
  cases hy : ratEval h y with
  | none =>
      have hv : 1 < (placeP1 K y).valuation h := (ratEval_eq_none_iff h y).mp hy
      rw [hsmul, TauCeti.Place.valuation_smul] at hv
      have hv' : 1 < (placeP1 K a).valuation (σ h) := by
        simpa using hv
      exact (ratEval_eq_none_iff (σ h) a).mpr hv'
  | some b =>
      have hv : (placeP1 K y).valuation (h - RatFunc.C b) < 1 :=
        (ratEval_eq_some_iff h y b).mp hy
      rw [hsmul, TauCeti.Place.valuation_smul] at hv
      have hCb : σ (RatFunc.C b) = RatFunc.C b := by
        rw [← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
      have hv' : (placeP1 K a).valuation (σ h - RatFunc.C b) < 1 := by
        simpa [map_sub, hCb] using hv
      exact (ratEval_eq_some_iff (σ h) a b).mpr hv'

end RatEval

section FiberAndSplitting

variable {K : Type*} [Field K]

/-- The place of `K⟮h⟯` corresponding to `b : Option K ≃ ℙ¹(K)` via `RatFunc K ≃ₐ[K] K⟮h⟯`. -/
noncomputable def placeAdjoin (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c)
    (b : Option K) : TauCeti.Place K K⟮h⟯ :=
  TauCeti.Place.map (RatFunc.algEquivOfTranscendental h (RatFunc.transcendental_of_ne_C h hh))
    (placeP1 K b)

lemma placeAdjoin_def (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c) (b : Option K) :
    placeAdjoin h hh b = TauCeti.Place.map
      (RatFunc.algEquivOfTranscendental h (RatFunc.transcendental_of_ne_C h hh))
      (placeP1 K b) := by rfl

lemma placeAdjoin_degree (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c) (b : Option K) :
    (placeAdjoin h hh b).degree = 1 := by
  rw [placeAdjoin_def, TauCeti.Place.degree_map, placeP1_degree]

lemma placeAdjoin_injective (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c) :
    Function.Injective (placeAdjoin h hh) := by
  intro b₁ b₂ hb
  rw [placeAdjoin_def, placeAdjoin_def, ← TauCeti.Place.mapEquiv_apply,
    ← TauCeti.Place.mapEquiv_apply] at hb
  exact placeP1_injective K ((TauCeti.Place.mapEquiv _).injective hb)

lemma eq_placeAdjoin_iff_degree_eq_one (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c)
    (Q : TauCeti.Place K K⟮h⟯) :
    (∃ b : Option K, Q = placeAdjoin h hh b) ↔ Q.degree = 1 := by
  let e := RatFunc.algEquivOfTranscendental h (RatFunc.transcendental_of_ne_C h hh)
  constructor
  · rintro ⟨b, rfl⟩
    exact placeAdjoin_degree h hh b
  · intro hQ
    have hdeg : (Q.map e.symm).degree = 1 := by
      rw [TauCeti.Place.degree_map]
      exact hQ
    obtain ⟨b, hb⟩ := (eq_placeP1_iff_degree_eq_one K (Q.map e.symm)).mpr hdeg
    refine ⟨b, ?_⟩
    rw [placeAdjoin_def, ← hb, TauCeti.Place.map_map_symm]

/-- Helper providing `FiniteDimensional K⟮h⟯ (RatFunc K)` from non-constancy. -/
lemma finiteDimensional_of_ne_C (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c) :
    FiniteDimensional K⟮h⟯ (RatFunc K) := by
  have hpos : 0 < Module.finrank K⟮h⟯ (RatFunc K) := by
    rw [finrank_adjoin_eq_ratDeg]
    exact ratDeg_pos_iff_ne_C.mpr hh
  exact Module.finite_of_finrank_pos hpos

private lemma ratEval_eq_of_restrict_placeP1_eq [DecidableEq K] (h : RatFunc K)
    (hh : ¬ ∃ c : K, h = RatFunc.C c) (a b : Option K)
    (hres :
      have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
      have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
      (placeP1 K a).restrict K K⟮h⟯ = placeAdjoin h hh b) :
    ratEval h a = b := by
  let : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
  let : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
  let e := RatFunc.algEquivOfTranscendental h (RatFunc.transcendental_of_ne_C h hh)
  have heX : (e RatFunc.X : RatFunc K) = h := RatFunc.algEquivOfTranscendental_X h _
  have hpos_e : 0 < TauCeti.Place.ramificationIdx K⟮h⟯ (placeP1 K a) :=
    TauCeti.Place.ramificationIdx_pos K⟮h⟯ (placeP1 K a)
  cases hb : b with
  | none =>
      rw [ratEval_eq_none_iff, one_lt_valuation_iff_ord_neg]
      have h1 : 1 < (placeAdjoin h hh none).valuation (e RatFunc.X) := by
        rw [placeAdjoin_def, TauCeti.Place.valuation_map_apply, placeP1_none]
        exact (TauCeti.Place.one_lt_valuation_X_iff_eq_infty (k := K)).mpr rfl
      have hord_lt : ((placeP1 K a).restrict K K⟮h⟯).ord (e RatFunc.X) < 0 := by
        rw [hres, hb]
        exact one_lt_valuation_iff_ord_neg.mp h1
      have hord_eq : (placeP1 K a).ord h =
          TauCeti.Place.ramificationIdx K⟮h⟯ (placeP1 K a) *
            ((placeP1 K a).restrict K K⟮h⟯).ord (e RatFunc.X) := by
        have ho := TauCeti.Place.ord_algebraMap_restrict
          (k := K) (F := K⟮h⟯) (F' := RatFunc K) (placeP1 K a) (e RatFunc.X)
        simpa [heX] using ho
      rw [hord_eq]
      exact Int.mul_neg_of_pos_of_neg (Int.natCast_pos.mpr hpos_e) hord_lt
  | some c =>
      rw [ratEval_eq_some_iff, valuation_lt_one_iff_ord_pos_or_zero]
      by_cases hhc : h - RatFunc.C c = 0
      · exact Or.inl hhc
      · refine Or.inr ?_
        have h1 : (placeAdjoin h hh (some c)).valuation
            (e RatFunc.X - algebraMap K K⟮h⟯ c) < 1 := by
          have hec : e (RatFunc.X - RatFunc.C c) = e RatFunc.X - algebraMap K K⟮h⟯ c := by
            rw [map_sub, ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
          rw [← hec, placeAdjoin_def, TauCeti.Place.valuation_map_apply]
          exact (ratEval_eq_some_iff (RatFunc.X : RatFunc K) (some c) c).mp (ratEval_X (some c))
        have hne_sub : e RatFunc.X - algebraMap K K⟮h⟯ c ≠ 0 := by
          intro h0
          apply hhc
          have h0' := congrArg (algebraMap K⟮h⟯ (RatFunc K)) h0
          simpa [heX, ← IsScalarTower.algebraMap_apply, RatFunc.algebraMap_eq_C] using h0'
        have hord_pos : 0 < ((placeP1 K a).restrict K K⟮h⟯).ord
            (e RatFunc.X - algebraMap K K⟮h⟯ c) := by
          rw [hres, hb]
          rcases valuation_lt_one_iff_ord_pos_or_zero.mp h1 with h0 | hp
          · exact absurd h0 hne_sub
          · exact hp
        have hpos_top := (TauCeti.Place.ord_algebraMap_pos_iff
          (k := K) (F := K⟮h⟯) (F' := RatFunc K) (placeP1 K a)
          (e RatFunc.X - algebraMap K K⟮h⟯ c)).mpr hord_pos
        simpa [map_sub, heX, ← IsScalarTower.algebraMap_apply, RatFunc.algebraMap_eq_C] using
          hpos_top

/-- Proposition `\ref{split com}` (`maina.tex:531-541`), generalized to all `a, b ∈ ℙ¹(K)`:
`ratEval h a = b` iff `placeP1 K a` lies over `placeAdjoin h hh b`. -/
theorem restrict_placeP1_eq_placeAdjoin_iff [DecidableEq K] (h : RatFunc K)
    (hh : ¬ ∃ c : K, h = RatFunc.C c) (a b : Option K) :
    have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
    have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
    (placeP1 K a).restrict K K⟮h⟯ = placeAdjoin h hh b ↔ ratEval h a = b := by
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
  have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
  refine ⟨fun hres ↦ ratEval_eq_of_restrict_placeP1_eq h hh a b hres, fun heval ↦ ?_⟩
  have hQdeg : ((placeP1 K a).restrict K K⟮h⟯).degree = 1 := by
    have hmul : TauCeti.Place.relativeDegree K K⟮h⟯ (placeP1 K a) *
        ((placeP1 K a).restrict K K⟮h⟯).degree = 1 := by
      rw [← TauCeti.Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict
        (k := K) (k' := K) (F := K⟮h⟯) (F' := RatFunc K) (placeP1 K a),
        Module.finrank_self, one_mul, placeP1_degree]
    exact Nat.eq_one_of_mul_eq_one_left hmul
  obtain ⟨b', hb'⟩ := (eq_placeAdjoin_iff_degree_eq_one h hh _).mpr hQdeg
  have heval' := ratEval_eq_of_restrict_placeP1_eq h hh a b' hb'
  rw [hb', heval'.symm.trans heval]

/-- The fiber `{a ∈ Option K | ratEval h a = b}` of `h` over `b ∈ ℙ¹(K)`. -/
def ratFiber [DecidableEq K] (h : RatFunc K) (b : Option K) : Set (Option K) :=
  {a : Option K | ratEval h a = b}

lemma mem_ratFiber_iff [DecidableEq K] {h : RatFunc K} {a b : Option K} :
    a ∈ ratFiber h b ↔ ratEval h a = b := by rfl

/-- Finite fiber `Finset` when `K` is finite. -/
noncomputable def ratFiberFin [Fintype K] [DecidableEq K] (h : RatFunc K) (b : Option K) :
    Finset (Option K) :=
  Finset.univ.filter fun a ↦ ratEval h a = b

lemma coe_ratFiberFin [Fintype K] [DecidableEq K] (h : RatFunc K) (b : Option K) :
    (ratFiberFin h b : Set (Option K)) = ratFiber h b := by
  ext a
  simp [ratFiberFin, mem_ratFiber_iff]

lemma ncard_ratFiber_eq_card_ratFiberFin [Fintype K] [DecidableEq K]
    (h : RatFunc K) (b : Option K) :
    (ratFiber h b).ncard = (ratFiberFin h b).card := by
  rw [← coe_ratFiberFin, Set.ncard_coe_finset]

/-- The set `T¹_split(h)` of points `b ∈ ℙ¹(K)` with maximal fiber size `deg h`. -/
def tSplitOne [DecidableEq K] (h : RatFunc K) : Set (Option K) :=
  {b : Option K | (ratFiber h b).ncard = ratDeg h}

lemma mem_tSplitOne_iff [DecidableEq K] {h : RatFunc K} {b : Option K} :
    b ∈ tSplitOne h ↔ (ratFiber h b).ncard = ratDeg h := by rfl

/-- Finite `Finset` version of `T¹_split(h)` when `K` is finite. -/
noncomputable def tSplitOneFin [Fintype K] [DecidableEq K] (h : RatFunc K) : Finset (Option K) :=
  Finset.univ.filter fun b ↦ (ratFiberFin h b).card = ratDeg h

lemma coe_tSplitOneFin [Fintype K] [DecidableEq K] (h : RatFunc K) :
    (tSplitOneFin h : Set (Option K)) = tSplitOne h := by
  ext b
  simp [tSplitOneFin, mem_tSplitOne_iff, ncard_ratFiber_eq_card_ratFiberFin]

lemma ncard_tSplitOne_eq_card_tSplitOneFin [Fintype K] [DecidableEq K] (h : RatFunc K) :
    (tSplitOne h).ncard = (tSplitOneFin h).card := by
  rw [← coe_tSplitOneFin, Set.ncard_coe_finset]

lemma finite_ratFiber [DecidableEq K] (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c)
    (b : Option K) : (ratFiber h b).Finite := by
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
  have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
  refine Set.Finite.of_finite_image (f := placeP1 K) ?_ (placeP1_injective K).injOn
  refine Set.Finite.subset (TauCeti.Place.finite_setOf_restrict_eq (k := K) (k' := K)
    (F := K⟮h⟯) (F' := RatFunc K) (placeAdjoin h hh b)) ?_
  rintro P ⟨a, ha, rfl⟩
  exact (restrict_placeP1_eq_placeAdjoin_iff h hh a b).mpr ha

lemma ncard_ratFiber_le_ratDeg [DecidableEq K] (h : RatFunc K)
    (hh : ¬ ∃ c : K, h = RatFunc.C c) (b : Option K) :
    (ratFiber h b).ncard ≤ ratDeg h := by
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
  have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
  let fibSet : Set (TauCeti.Place K (RatFunc K)) :=
    {P | P.restrict K K⟮h⟯ = placeAdjoin h hh b}
  have hfin : fibSet.Finite := TauCeti.Place.finite_setOf_restrict_eq (k := K) (k' := K)
    (F := K⟮h⟯) (F' := RatFunc K) (placeAdjoin h hh b)
  have hsub : placeP1 K '' ratFiber h b ⊆ fibSet := by
    rintro P ⟨a, ha, rfl⟩
    exact (restrict_placeP1_eq_placeAdjoin_iff h hh a b).mpr ha
  have hle1 : (ratFiber h b).ncard ≤ hfin.toFinset.card := by
    rw [← Set.ncard_image_of_injective (ratFiber h b) (placeP1_injective K),
      ← Set.ncard_coe_finset hfin.toFinset]
    simpa [Set.Finite.coe_toFinset] using Set.ncard_le_ncard hsub hfin
  have hfund := TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField
    K K⟮h⟯ (Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh))
    (placeAdjoin h hh b) (s := hfin.toFinset) (fun P' ↦ hfin.mem_toFinset)
  have hcard_le : hfin.toFinset.card ≤ Module.finrank K⟮h⟯ (RatFunc K) := by
    calc
      hfin.toFinset.card = ∑ _P' ∈ hfin.toFinset, 1 := by simp
      _ ≤ ∑ P' ∈ hfin.toFinset,
          TauCeti.Place.ramificationIdx K⟮h⟯ P' * TauCeti.Place.relativeDegree K K⟮h⟯ P' := by
            refine Finset.sum_le_sum fun P' _ ↦ Nat.mul_pos
              (TauCeti.Place.ramificationIdx_pos K⟮h⟯ P')
              (TauCeti.Place.one_le_relativeDegree K K⟮h⟯ P')
      _ = Module.finrank K⟮h⟯ (RatFunc K) := hfund
  rw [← finrank_adjoin_eq_ratDeg]
  exact hle1.trans hcard_le

lemma card_ratFiberFin_le_ratDeg [Fintype K] [DecidableEq K] (h : RatFunc K)
    (hh : ¬ ∃ c : K, h = RatFunc.C c) (b : Option K) :
    (ratFiberFin h b).card ≤ ratDeg h := by
  rw [← ncard_ratFiber_eq_card_ratFiberFin]
  exact ncard_ratFiber_le_ratDeg h hh b

/-- Proposition `\ref{split com}` part 2 (`maina.tex:538-540`): `# h⁻¹(b) = deg(h)` iff
`placeAdjoin h hh b` splits totally in `K(x) / K(h)`. -/
theorem ncard_ratFiber_eq_ratDeg_iff_isSplitCompletely [DecidableEq K] (h : RatFunc K)
    (hh : ¬ ∃ c : K, h = RatFunc.C c) (b : Option K) :
    have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
    have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
    (ratFiber h b).ncard = ratDeg h ↔
      (placeAdjoin h hh b).IsSplitCompletely (k' := K) (F' := RatFunc K) := by
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
  have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
  let fibSet : Set (TauCeti.Place K (RatFunc K)) :=
    {P | P.restrict K K⟮h⟯ = placeAdjoin h hh b}
  have hfin : fibSet.Finite := TauCeti.Place.finite_setOf_restrict_eq (k := K) (k' := K)
    (F := K⟮h⟯) (F' := RatFunc K) (placeAdjoin h hh b)
  constructor
  · intro heq
    have hsub : placeP1 K '' ratFiber h b ⊆ fibSet := by
      rintro P ⟨a, ha, rfl⟩
      exact (restrict_placeP1_eq_placeAdjoin_iff h hh a b).mpr ha
    have hcard_le : ratDeg h ≤ fibSet.ncard := by
      rw [← heq, ← Set.ncard_image_of_injective (ratFiber h b) (placeP1_injective K)]
      exact Set.ncard_le_ncard hsub hfin
    have hfund := TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField
      K K⟮h⟯ (Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh))
      (placeAdjoin h hh b) (s := hfin.toFinset) (fun P' ↦ hfin.mem_toFinset)
    have hcard_eq : fibSet.ncard = Module.finrank K⟮h⟯ (RatFunc K) := by
      apply le_antisymm
      · calc
          fibSet.ncard = hfin.toFinset.card := by
            rw [← Set.ncard_coe_finset hfin.toFinset, Set.Finite.coe_toFinset]
          _ = ∑ _P' ∈ hfin.toFinset, 1 := by simp
          _ ≤ ∑ P' ∈ hfin.toFinset,
              TauCeti.Place.ramificationIdx K⟮h⟯ P' *
                TauCeti.Place.relativeDegree K K⟮h⟯ P' := by
              refine Finset.sum_le_sum fun P' _ ↦ Nat.mul_pos
                (TauCeti.Place.ramificationIdx_pos K⟮h⟯ P')
                (TauCeti.Place.one_le_relativeDegree K K⟮h⟯ P')
          _ = Module.finrank K⟮h⟯ (RatFunc K) := hfund
      · rwa [finrank_adjoin_eq_ratDeg]
    exact (TauCeti.Place.isSplitCompletely_iff (placeAdjoin h hh b) (k' := K)
      (F' := RatFunc K)).mpr ⟨inferInstance, hcard_eq⟩
  · intro hsplit
    have hbij : Set.BijOn (placeP1 K) (ratFiber h b) fibSet := by
      refine ⟨fun a ha ↦ (restrict_placeP1_eq_placeAdjoin_iff h hh a b).mpr ha,
        (placeP1_injective K).injOn, fun P hP ↦ ?_⟩
      have hPdeg1 : P.degree = 1 :=
        TauCeti.Place.IsSplitCompletely.degree_eq_one
          (k := K) (F := K⟮h⟯) (L := RatFunc K) hsplit (placeAdjoin_degree h hh b) hP
      obtain ⟨a, rfl⟩ := (eq_placeP1_iff_degree_eq_one K P).mpr hPdeg1
      exact ⟨a, (restrict_placeP1_eq_placeAdjoin_iff h hh a b).mp hP, rfl⟩
    rw [hbij.ncard_eq, ((TauCeti.Place.isSplitCompletely_iff (placeAdjoin h hh b)
      (k' := K) (F' := RatFunc K)).mp hsplit).2, finrank_adjoin_eq_ratDeg]

theorem tSplitOne_bijOn_places [DecidableEq K] (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c) :
    have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
    have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
    Set.BijOn (placeAdjoin h hh) (tSplitOne h)
      {Q : TauCeti.Place K K⟮h⟯ |
        Q.degree = 1 ∧ Q.IsSplitCompletely (k' := K) (F' := RatFunc K)} := by
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
  have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
  refine ⟨fun b hb ↦ ⟨placeAdjoin_degree h hh b,
    (ncard_ratFiber_eq_ratDeg_iff_isSplitCompletely h hh b).mp hb⟩,
    (placeAdjoin_injective h hh).injOn, fun Q ⟨hQ1, hQsplit⟩ ↦ ?_⟩
  obtain ⟨b, rfl⟩ := (eq_placeAdjoin_iff_degree_eq_one h hh Q).mpr hQ1
  exact ⟨b, (ncard_ratFiber_eq_ratDeg_iff_isSplitCompletely h hh b).mpr hQsplit, rfl⟩

end FiberAndSplitting

section EquivalenceAndPolynomials

variable {K : Type*} [Field K]

/-- Equivalence of rational functions (`maina.tex:1093-1100`): `K⟮f⟯ = K⟮g⟯` (for non-constant `g`)
iff `f` is obtained from `g` by left composition with a linear fractional transformation
`(a g + b) / (c g + d)` with `a d - b c ≠ 0`. -/
theorem adjoin_eq_adjoin_iff_exists_mobius {f g : RatFunc K}
    (hg : ¬ ∃ c : K, g = RatFunc.C c) :
    K⟮f⟯ = K⟮g⟯ ↔ ∃ a b c d : K, a * d - b * c ≠ 0 ∧
      f = (RatFunc.C a * g + RatFunc.C b) / (RatFunc.C c * g + RatFunc.C d) := by
  let e := RatFunc.algEquivOfTranscendental g (RatFunc.transcendental_of_ne_C g hg)
  have heX : (e RatFunc.X : RatFunc K) = g := RatFunc.algEquivOfTranscendental_X g _
  have heC (u : K) : ((e (RatFunc.C u) : K⟮g⟯) : RatFunc K) = RatFunc.C u := by
    rw [← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
    rfl
  constructor
  · intro heq
    have hf_mem : f ∈ K⟮g⟯ := by
      rw [← heq]
      exact IntermediateField.mem_adjoin_simple_self K f
    let f₀ : K⟮g⟯ := ⟨f, hf_mem⟩
    have hg_mem : g ∈ K⟮f⟯ := by
      rw [heq]
      exact IntermediateField.mem_adjoin_simple_self K g
    have hpre_top : IntermediateField.adjoin K {e.symm f₀} = ⊤ := by
      let S := IntermediateField.adjoin K {e.symm f₀}
      have hf_in_map : f ∈ (S.map (K⟮g⟯.val.comp e.toAlgHom)) := by
        refine ⟨e.symm f₀, IntermediateField.mem_adjoin_simple_self K _, ?_⟩
        simp [f₀]
      have hK_le : K⟮f⟯ ≤ S.map (K⟮g⟯.val.comp e.toAlgHom) :=
        IntermediateField.adjoin_simple_le_iff.mpr hf_in_map
      have hg_in_map : g ∈ (S.map (K⟮g⟯.val.comp e.toAlgHom)) := hK_le hg_mem
      obtain ⟨y, hyS, hy_eq⟩ := hg_in_map
      have hXy : RatFunc.X = y := by
        apply e.injective
        apply Subtype.ext
        simpa [heX] using hy_eq.symm
      rw [← top_le_iff, ← RatFunc.adjoin_X (K := K), IntermediateField.adjoin_simple_le_iff]
      exact hXy ▸ hyS
    obtain ⟨a, b, c, d, hdet, hmob⟩ := RatFunc.exists_mobiusOf_eq_of_adjoin_eq_top hpre_top
    refine ⟨a, b, c, d, hdet, ?_⟩
    let φ : RatFunc K →ₐ[K] RatFunc K := K⟮g⟯.val.comp e.toAlgHom
    have hφX : φ RatFunc.X = g := heX
    have hφC (u : K) : φ (RatFunc.C u) = RatFunc.C u := by
      rw [← RatFunc.algebraMap_eq_C, AlgHom.commutes]
    have happ : f = φ (RatFunc.mobiusOf a b c d) := by
      have hm := congrArg (fun z ↦ (e z : RatFunc K)) hmob
      have hef : (e (e.symm f₀) : RatFunc K) = f := by simp [f₀]
      rw [hef] at hm
      exact hm.symm
    rw [happ, RatFunc.mobiusOf_def]
    simp only [map_div₀, map_add, map_mul, hφC, hφX]
  · rintro ⟨a, b, c, d, hdet, rfl⟩
    have hcg : RatFunc.C c * g + RatFunc.C d ≠ 0 := by
      intro h0
      have hc0 : c = 0 := by
        by_contra hc
        apply hg
        refine ⟨-d * c⁻¹, ?_⟩
        have hCinv : (RatFunc.C c : RatFunc K) * RatFunc.C c⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hc, map_one]
        have h' := congrArg (· * RatFunc.C c⁻¹) h0
        simp only [zero_mul, add_mul] at h'
        have h'' : g + RatFunc.C (d * c⁻¹) = 0 := by
          calc
            g + RatFunc.C (d * c⁻¹)
                = (RatFunc.C c * RatFunc.C c⁻¹) * g + RatFunc.C d * RatFunc.C c⁻¹ := by
                  rw [hCinv, one_mul, map_mul]
            _ = RatFunc.C c * g * RatFunc.C c⁻¹ + RatFunc.C d * RatFunc.C c⁻¹ := by ring
            _ = 0 := h'
        rw [eq_neg_iff_add_eq_zero.mpr h'', ← map_neg, neg_mul]
      have hd0 : d = 0 := by
        rw [hc0, map_zero, zero_mul, zero_add] at h0
        exact RatFunc.C_injective (by simpa using h0)
      apply hdet
      rw [hc0, hd0, mul_zero, mul_zero, sub_self]
    let f' := (RatFunc.C a * g + RatFunc.C b) / (RatFunc.C c * g + RatFunc.C d)
    change K⟮f'⟯ = K⟮g⟯
    have hf'_den : (-RatFunc.C c * f' + RatFunc.C a) ≠ 0 := by
      intro h0
      have h1 : (-RatFunc.C c * (RatFunc.C a * g + RatFunc.C b) +
          RatFunc.C a * (RatFunc.C c * g + RatFunc.C d)) = 0 := by
        have hm := congrArg (· * (RatFunc.C c * g + RatFunc.C d)) h0
        simp only [f', add_mul, mul_assoc, div_mul_cancel₀ _ hcg, zero_mul] at hm
        exact hm
      have h2 : RatFunc.C (a * d - b * c) = 0 := by
        simp only [map_sub, map_mul]
        linear_combination h1
      exact hdet (RatFunc.C_injective (by simpa using h2))
    have hg_eq : g = (RatFunc.C d * f' - RatFunc.C b) / (-RatFunc.C c * f' + RatFunc.C a) := by
      have hf_id : f' * (RatFunc.C c * g + RatFunc.C d) = RatFunc.C a * g + RatFunc.C b :=
        div_mul_cancel₀ _ hcg
      have hmul : g * (-RatFunc.C c * f' + RatFunc.C a) = RatFunc.C d * f' - RatFunc.C b := by
        linear_combination -hf_id
      exact (eq_div_iff hf'_den).mpr hmul
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact div_mem
        (add_mem (mul_mem (IntermediateField.algebraMap_mem _ a)
          (IntermediateField.mem_adjoin_simple_self K g))
          (IntermediateField.algebraMap_mem _ b))
        (add_mem (mul_mem (IntermediateField.algebraMap_mem _ c)
          (IntermediateField.mem_adjoin_simple_self K g))
          (IntermediateField.algebraMap_mem _ d))
    · rw [IntermediateField.adjoin_simple_le_iff, hg_eq]
      exact div_mem
        (sub_mem (mul_mem (IntermediateField.algebraMap_mem _ d)
          (IntermediateField.mem_adjoin_simple_self K f'))
          (IntermediateField.algebraMap_mem _ b))
        (add_mem (mul_mem (neg_mem (IntermediateField.algebraMap_mem _ c))
          (IntermediateField.mem_adjoin_simple_self K f'))
          (IntermediateField.algebraMap_mem _ a))

/-- Remark (`maina.tex:1160-1167`): if `h` has two distinct poles including `∞` (`none`) and a
finite point `some a`, then `h` is not Möbius-equivalent (`K⟮h⟯ = K⟮p⟯`) to any `p ∈ K[X]`. -/
theorem not_adjoin_eq_polynomial_of_pole_none_and_some [DecidableEq K] {h : RatFunc K}
    (hh : ¬ ∃ c : K, h = RatFunc.C c) (a : K)
    (hnone : ratEval h none = none) (hsome : ratEval h (some a) = none) (p : K[X]) :
    K⟮h⟯ ≠ K⟮algebraMap K[X] (RatFunc K) p⟯ := by
  intro heq
  set g : RatFunc K := algebraMap K[X] (RatFunc K) p
  have hg : ¬ ∃ c : K, g = RatFunc.C c := by
    intro hgC
    have hfin : Module.finrank K⟮g⟯ (RatFunc K) = 0 := by
      rw [finrank_adjoin_eq_ratDeg]
      exact ratDeg_eq_zero_iff.mpr hgC
    rw [← heq, finrank_adjoin_eq_ratDeg] at hfin
    exact (ratDeg_pos_iff_ne_C.mpr hh).ne' hfin
  obtain ⟨α, β, γ, δ, hdet, heqh⟩ := (adjoin_eq_adjoin_iff_exists_mobius hg).mp heq
  have hp_pos : 0 < p.natDegree := by
    by_contra! hp0
    have hle : p.natDegree = 0 := Nat.eq_zero_of_le_zero hp0
    apply hg
    refine ⟨p.coeff 0, ?_⟩
    dsimp only [g]
    conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hle, RatFunc.algebraMap_C]
  have hp_ne : p ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hp_pos
  have hnum_poly : (RatFunc.C α * g + RatFunc.C β) =
      algebraMap K[X] (RatFunc K) (Polynomial.C α * p + Polynomial.C β) := by
    simp [g, map_add, map_mul, RatFunc.algebraMap_C]
  have hden_poly : (RatFunc.C γ * g + RatFunc.C δ) =
      algebraMap K[X] (RatFunc K) (Polynomial.C γ * p + Polynomial.C δ) := by
    simp [g, map_add, map_mul, RatFunc.algebraMap_C]
  have hden_ne : Polynomial.C γ * p + Polynomial.C δ ≠ 0 := by
    intro h0
    have hev := congrArg (fun q : K[X] ↦ q.coeff p.natDegree) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      hp_pos.ne', ite_false, add_zero, Polynomial.coeff_zero] at hev
    have hγ0 : γ = 0 := by
      have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
      exact (mul_eq_zero.mp hev).resolve_right hlc
    rw [hγ0, map_zero, zero_mul, zero_add] at h0
    have hδ0 : δ = 0 := by simpa using congrArg (Polynomial.eval 0) h0
    apply hdet
    rw [hγ0, hδ0, mul_zero, mul_zero, sub_self]
  by_cases hγ : γ = 0
  · subst hγ
    have hδ : δ ≠ 0 := by
      intro h0
      subst h0
      simp at hdet
    have hq : h = algebraMap K[X] (RatFunc K)
        (Polynomial.C (α * δ⁻¹) * p + Polynomial.C (β * δ⁻¹)) := by
      have hδC : (RatFunc.C δ : RatFunc K) ≠ 0 := C_ne_zero_of hδ
      rw [heqh, hnum_poly, hden_poly]
      simp only [map_zero, zero_mul, zero_add, RatFunc.algebraMap_C, map_add, map_mul, map_inv₀]
      field_simp [hδC]
    have heval_some : (placeP1 K (some a)).valuation h ≤ 1 := by
      rw [hq, placeP1_some, TauCeti.Place.valuation_adicOfIrreducible
        (Polynomial.irreducible_X_sub_C a)]
      have hdvd : ¬ Polynomial.X - Polynomial.C a ∣
          (algebraMap K[X] (RatFunc K)
            (Polynomial.C (α * δ⁻¹) * p + Polynomial.C (β * δ⁻¹))).denom := by
        rw [RatFunc.denom_algebraMap]
        intro hd
        exact (Polynomial.irreducible_X_sub_C a).not_isUnit (isUnit_of_dvd_one hd)
      exact (TauCeti.Place.valuation_ofIrreducible_le_one_iff
        (Polynomial.irreducible_X_sub_C a) _).mpr hdvd
    exact absurd ((ratEval_eq_none_iff h (some a)).mp hsome) (not_lt.mpr heval_some)
  · have hdeg_den : (Polynomial.C γ * p + Polynomial.C δ).natDegree = p.natDegree := by
      have hd1 : (Polynomial.C γ * p).natDegree = p.natDegree := Polynomial.natDegree_C_mul hγ
      have hd2 : (Polynomial.C δ : K[X]).natDegree < (Polynomial.C γ * p).natDegree := by
        simpa [hd1] using hp_pos
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hd2, hd1]
    have hdeg_num : (Polynomial.C α * p + Polynomial.C β).natDegree ≤ p.natDegree := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      exact max_le (Polynomial.natDegree_C_mul_le α p) (by simp)
    have hcop_lin : IsCoprime (Polynomial.C α * p + Polynomial.C β)
        (Polynomial.C γ * p + Polynomial.C δ) := by
      refine ⟨Polynomial.C (-γ * (α * δ - β * γ)⁻¹), Polynomial.C (α * (α * δ - β * γ)⁻¹), ?_⟩
      have hCinv : (Polynomial.C (α * δ - β * γ) : K[X]) *
          Polynomial.C (α * δ - β * γ)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hdet, map_one]
      calc
        Polynomial.C (-γ * (α * δ - β * γ)⁻¹) * (Polynomial.C α * p + Polynomial.C β) +
            Polynomial.C (α * (α * δ - β * γ)⁻¹) * (Polynomial.C γ * p + Polynomial.C δ)
            = Polynomial.C (α * δ - β * γ) * Polynomial.C (α * δ - β * γ)⁻¹ := by
              simp only [map_mul, map_sub, map_neg]
              ring
        _ = 1 := hCinv
    have hnone_eval := ratEval_of_div_none hcop_lin hden_ne
    rw [← hnum_poly, ← hden_poly, ← heqh, hnone] at hnone_eval
    have hnot_lt : ¬ (Polynomial.C γ * p + Polynomial.C δ).natDegree <
        (Polynomial.C α * p + Polynomial.C β).natDegree :=
      not_lt.mpr (hdeg_num.trans_eq hdeg_den.symm)
    simp only [hnot_lt, ite_false] at hnone_eval
    split_ifs at hnone_eval

end EquivalenceAndPolynomials

end Papers.arxiv_2605_11465
