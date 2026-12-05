module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Niedbala Giraudin, "The proportion of
   polynomials over F_2 with positive orthogonal multiplicity", arXiv:2610.02352,
   https://arxiv.org/abs/2610.02352. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Continuant
public import Papers.arxiv_2610_02352.OrthoMultiplicity

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Orthogonal Polynomial Functionals over $\mathbb{F}_2[T] / (f)$

This module establishes the bijection between unit-degree continuant representations
`w ∈ unitDegWords f.natDegree` with `K(w) = f` and orthogonal linear functionals
`L : (F2Poly ⧸ Ideal.span {f}) →ₗ[ZMod 2] ZMod 2` satisfying `L 1 = 1` and
`L ((X ^ 2 + X) * u ^ 2 + u) = 0` for `deg u + 2 ≤ deg f`, yielding
`orthoMultiplicity f = Nat.card {L // IsOrthoFunctional f L}` (used in Equation (2),
Blackburn 1998 Proposition 2).

## Main declarations

- `Papers.«arxiv-2610.02352».QuotF2`: the quotient ring `F2Poly ⧸ Ideal.span {f}`.
- `Papers.«arxiv-2610.02352».DualF2`: the $\mathbb{F}_2$-linear dual `QuotF2 f →ₗ[ZMod 2] ZMod 2`.
- `Papers.«arxiv-2610.02352».IsOrthoFunctional`: Blackburn's orthogonal functional condition.
- `Papers.«arxiv-2610.02352».orthoPolySeq`: the orthogonal polynomial sequence associated to `L`.
- `Papers.«arxiv-2610.02352».orthoMultiplicity_eq_natCard_isOrthoFunctional`: bijection between
  words `w` with `K(w) = f` and orthogonal functionals `L`.

## Source correspondence

`main.tex` Equation (2) (`eq:bl`, L80–83, Blackburn 1998 Prop. 2).
-/

public section

namespace Papers.arxiv_2610_02352

open Polynomial

/-- The quotient ring $\mathbb{F}_2[T]/(f)$ for an arbitrary `f : F2Poly`. -/
abbrev QuotF2 (f : F2Poly) := F2Poly ⧸ Ideal.span {f}

/-- The $\mathbb{F}_2$-linear dual space of `QuotF2 f`. -/
abbrev DualF2 (f : F2Poly) := QuotF2 f →ₗ[ZMod 2] ZMod 2

/-- Blackburn's orthogonal functional predicate: `L 1 = 1` and
`L ((X ^ 2 + X) * u ^ 2 + u mod f) = 0` for all `u` with `deg u + 2 ≤ deg f`. -/
def IsOrthoFunctional (f : F2Poly) (L : DualF2 f) : Prop :=
  L 1 = 1 ∧
    ∀ u : F2Poly, u.natDegree + 2 ≤ f.natDegree →
      L (Ideal.Quotient.mk (Ideal.span {f}) ((X ^ 2 + X) * u ^ 2 + u)) = 0

/-- Unfolding lemma for `IsOrthoFunctional`. -/
theorem isOrthoFunctional_def (f : F2Poly) (L : DualF2 f) :
    IsOrthoFunctional f L ↔
      L 1 = 1 ∧
        ∀ u : F2Poly, u.natDegree + 2 ≤ f.natDegree →
          L (Ideal.Quotient.mk (Ideal.span {f}) ((X ^ 2 + X) * u ^ 2 + u)) = 0 :=
  Iff.rfl

private lemma vanish_of_vanish_on_monicSeq {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (φ : F2Poly →ₗ[ZMod 2] M) (B : ℕ → F2Poly) {N : ℕ}
    (hB_mon : ∀ s < N, (B s).Monic) (hB_deg : ∀ s < N, (B s).natDegree = s)
    (hφ : ∀ s < N, φ (B s) = 0) : ∀ {p : F2Poly}, p.natDegree < N → φ p = 0 := by
  have aux : ∀ m : ℕ, ∀ p : F2Poly, p.natDegree < m → p.natDegree < N → φ p = 0 := by
    intro m; induction m with
    | zero => intro p hp; omega
    | succ m ih =>
      intro p hp hpN; by_cases hp0 : p = 0; · simp [hp0]
      have hsplit : p = B p.natDegree + (p - B p.natDegree) := by ring
      rw [hsplit, map_add, hφ p.natDegree hpN, zero_add]
      rcases natDegree_sub_monic_lt hp0 (hB_mon p.natDegree hpN) (hB_deg p.natDegree hpN) with
          h0 | hlt
      · simp [h0]
      · exact ih _ (by omega) (by omega)
  exact fun {p} hpN ↦ aux p.natDegree.succ p (Nat.lt_succ_self _) hpN

private lemma eq_zero_of_ortho_on_monicSeq {f : F2Poly}
    (L : DualF2 f) (B : ℕ → F2Poly) {N : ℕ}
    (hB_mon : ∀ s < N, (B s).Monic) (hB_deg : ∀ s < N, (B s).natDegree = s)
    (hB_ortho : ∀ i < N, ∀ j < N,
      L (Ideal.Quotient.mk (Ideal.span {f}) (B i * B j)) = if i = j then 1 else 0) :
    ∀ {p : F2Poly}, p.natDegree < N →
      (∀ j < N, L (Ideal.Quotient.mk (Ideal.span {f}) (p * B j)) = 0) → p = 0 := by
  set mk := Ideal.Quotient.mk (Ideal.span {f})
  have aux : ∀ m : ℕ, ∀ p : F2Poly, p.natDegree < m → p.natDegree < N →
      (∀ j < N, L (mk (p * B j)) = 0) → p = 0 := by
    intro m; induction m with
    | zero => intro p hp; omega
    | succ m ih =>
      intro p hp hpN horth; by_cases hp0 : p = 0; · exact hp0
      set s := p.natDegree
      have hval := horth s hpN
      have hpair_sub : L (mk ((p - B s) * B s)) = 0 := by
        rcases natDegree_sub_monic_lt hp0 (hB_mon s hpN) (hB_deg s hpN) with h0 | hlt
        · simp [h0]
        · let ψ : F2Poly →ₗ[ZMod 2] ZMod 2 :=
            { toFun := fun q ↦ L (mk (q * B s))
              map_add' := fun q1 q2 ↦ by
                have : (q1 + q2) * B s = q1 * B s + q2 * B s := by ring
                rw [this, map_add, map_add]
              map_smul' := fun c q ↦ by rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp }
          exact vanish_of_vanish_on_monicSeq ψ B
            (fun r hr ↦ hB_mon r (by omega)) (fun r hr ↦ hB_deg r (by omega))
            (fun r hr ↦ by
              change L (mk (B r * B s)) = 0
              rw [hB_ortho r (by omega) s hpN,
                ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]) hlt
      have hss := hB_ortho s hpN s hpN
      simp only [↓reduceIte] at hss
      have hsplit : p * B s = B s * B s + (p - B s) * B s := by ring
      rw [hsplit, map_add, map_add, hss, hpair_sub, add_zero] at hval
      exact absurd hval one_ne_zero
  exact fun {p} hpN horth ↦ aux p.natDegree.succ p (Nat.lt_succ_self _) hpN horth

private noncomputable def suffixContinuant (w : List F2Poly) (k : ℕ) : F2Poly :=
  GenContFract.continuant ((w.drop (w.length - k)).reverse)

private lemma isUnitDegWord_suffix {w : List F2Poly} (hw : IsUnitDegWord w) (k : ℕ) :
    IsUnitDegWord ((w.drop (w.length - k)).reverse) := by
  rw [isUnitDegWord_def]
  exact fun a ha ↦ (isUnitDegWord_def _).mp hw a (List.mem_of_mem_drop (List.mem_reverse.mp ha))

private lemma monic_suffixContinuant {w : List F2Poly} (hw : IsUnitDegWord w) (k : ℕ) :
    (suffixContinuant w k).Monic :=
  monic_continuant_of_isUnitDegWord (isUnitDegWord_suffix hw k)

private lemma natDegree_suffixContinuant {w : List F2Poly} (hw : IsUnitDegWord w)
    {k : ℕ} (hk : k ≤ w.length) : (suffixContinuant w k).natDegree = k := by
  rw [suffixContinuant, natDegree_continuant_of_isUnitDegWord (isUnitDegWord_suffix hw k)]
  simp [List.length_drop]; omega

private lemma suffixContinuant_zero (w : List F2Poly) : suffixContinuant w 0 = 1 := by
  simp [suffixContinuant]

private lemma suffixContinuant_length (w : List F2Poly) :
    suffixContinuant w w.length = GenContFract.continuant w := by
  simp [suffixContinuant]

private lemma suffixContinuant_one {w : List F2Poly} (hw : 1 ≤ w.length) :
    suffixContinuant w 1 = w[w.length - 1] := by
  have hdrop : w.drop (w.length - 1) = [w[w.length - 1]] := by
    rw [List.drop_eq_getElem_cons (by omega)]
    simp [List.drop_of_length_le (by omega : w.length ≤ w.length - 1 + 1)]
  simp [suffixContinuant, hdrop]

private lemma suffixContinuant_succ_succ {w : List F2Poly} {k : ℕ} (hk : k + 2 ≤ w.length) :
    suffixContinuant w (k + 2) =
      w[w.length - (k + 2)] * suffixContinuant w (k + 1) + suffixContinuant w k := by
  have hdrop : w.drop (w.length - (k + 2)) =
      w[w.length - (k + 2)] :: w.drop (w.length - (k + 1)) := by
    rw [List.drop_eq_getElem_cons (by omega)]; congr 2; omega
  have hdrop1 : w.drop (w.length - (k + 1)) =
      w[w.length - (k + 1)] :: w.drop (w.length - k) := by
    rw [List.drop_eq_getElem_cons (by omega)]; congr 2; omega
  have hrev1 : (w.drop (w.length - (k + 1))).reverse =
      (w.drop (w.length - k)).reverse ++ [w[w.length - (k + 1)]] := by
    rw [hdrop1, List.reverse_cons]
  have hrev2 : (w.drop (w.length - (k + 2))).reverse =
      (w.drop (w.length - k)).reverse ++ [w[w.length - (k + 1)], w[w.length - (k + 2)]] := by
    rw [hdrop, hdrop1, List.reverse_cons, List.reverse_cons]; simp
  simp only [suffixContinuant, hrev2, GenContFract.continuant_concat_two, hrev1, mul_comm]

private lemma suffixContinuant_succ {w : List F2Poly} {k : ℕ} (hk : k + 1 ≤ w.length) :
    suffixContinuant w (k + 1) =
      w[w.length - (k + 1)] * suffixContinuant w k +
        (if k = 0 then 0 else suffixContinuant w (k - 1)) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [suffixContinuant_one hk, suffixContinuant_zero]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    exact suffixContinuant_succ_succ hk

private noncomputable def evalInBasis (w : List F2Poly) (hw : IsUnitDegWord w) (r : F2Poly) :
    ZMod 2 :=
  if r = 0 then 0
  else if r.natDegree < w.length then
    let sub := r - suffixContinuant w r.natDegree
    (if r.natDegree = 0 then 1 else 0) +
      if sub = 0 then 0 else evalInBasis w hw sub
  else 0
termination_by r.natDegree
decreasing_by
  have hr0 : r ≠ 0 := by assumption
  have hr_lt : r.natDegree < w.length := by assumption
  have hsub : r - suffixContinuant w r.natDegree ≠ 0 := by assumption
  rcases natDegree_sub_monic_lt hr0 (monic_suffixContinuant hw r.natDegree)
      (natDegree_suffixContinuant hw hr_lt.le) with h0 | hlt
  · exact absurd h0 hsub
  · exact hlt

private lemma evalInBasis_zero (w : List F2Poly) (hw : IsUnitDegWord w) :
    evalInBasis w hw 0 = 0 := by
  conv_lhs => unfold evalInBasis
  simp

private lemma evalInBasis_of_ne_zero {w : List F2Poly} (hw : IsUnitDegWord w)
    {r : F2Poly} (hr0 : r ≠ 0) (hr_lt : r.natDegree < w.length) :
    evalInBasis w hw r =
      (if r.natDegree = 0 then 1 else 0) +
        evalInBasis w hw (r - suffixContinuant w r.natDegree) := by
  conv_lhs => unfold evalInBasis
  simp only [hr0, ↓reduceIte, hr_lt]
  by_cases hsub : r - suffixContinuant w r.natDegree = 0
  · simp [hsub, evalInBasis_zero]
  · simp [hsub]

private lemma evalInBasis_suffixContinuant {w : List F2Poly} (hw : IsUnitDegWord w)
    {k : ℕ} (hk : k < w.length) :
    evalInBasis w hw (suffixContinuant w k) = if k = 0 then 1 else 0 := by
  have hdeg : (suffixContinuant w k).natDegree = k := natDegree_suffixContinuant hw (by omega)
  have h1 := evalInBasis_of_ne_zero hw (monic_suffixContinuant hw k).ne_zero (by rwa [hdeg])
  rwa [hdeg, sub_self, evalInBasis_zero, add_zero] at h1

private lemma evalInBasis_add {w : List F2Poly} (hw : IsUnitDegWord w) :
    ∀ {m : ℕ} {a b : F2Poly}, a.natDegree < m → b.natDegree < m →
      a.natDegree < w.length → b.natDegree < w.length →
      evalInBasis w hw (a + b) = evalInBasis w hw a + evalInBasis w hw b
  | 0, _, _, ha, _, _, _ => by omega
  | m + 1, a, b, ha, hb, haw, hbw => by
    have hle_case : ∀ x y : F2Poly, x.natDegree < m + 1 → y.natDegree < m + 1 →
        x.natDegree ≤ y.natDegree → x.natDegree < w.length → y.natDegree < w.length →
        evalInBasis w hw (x + y) = evalInBasis w hw x + evalInBasis w hw y := by
      intro x y hx hy hxy hxw hyw
      by_cases hx0 : x = 0; · simp [hx0, evalInBasis_zero]
      by_cases hy0 : y = 0; · simp [hy0, evalInBasis_zero]
      have hxyw : (x + y).natDegree < w.length :=
        lt_of_le_of_lt (Polynomial.natDegree_add_le x y) (max_lt hxw hyw)
      rcases lt_or_eq_of_le hxy with hlt | heq
      · have hxy0 : x + y ≠ 0 := by
          intro h
          have hdeg0 : (x + y).natDegree = 0 := by simp [h]
          rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt] at hdeg0
          omega
        rw [evalInBasis_of_ne_zero hw hxy0 hxyw, evalInBasis_of_ne_zero hw hy0 hyw,
          Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt]
        have hsub_lt : y - suffixContinuant w y.natDegree = 0 ∨
            (y - suffixContinuant w y.natDegree).natDegree < y.natDegree :=
          natDegree_sub_monic_lt hy0 (monic_suffixContinuant hw y.natDegree)
            (natDegree_suffixContinuant hw (by omega))
        have hsub_deg : (y - suffixContinuant w y.natDegree).natDegree < m := by
          rcases hsub_lt with h0 | hlt2
          · simp [h0]; omega
          · omega
        have hsub_w : (y - suffixContinuant w y.natDegree).natDegree < w.length := by
          rcases hsub_lt with h0 | hlt2
          · simp [h0]; omega
          · omega
        rw [(by ring : x + y - suffixContinuant w y.natDegree =
            x + (y - suffixContinuant w y.natDegree)),
          evalInBasis_add hw (by omega) hsub_deg hxw hsub_w]; ring
      · by_cases hxy0 : x + y = 0
        · have hy_eq : y = x := by
            calc y = (x + x) + y := by rw [CharTwo.add_self_eq_zero, zero_add]
              _ = x + (x + y) := add_assoc _ _ _
              _ = x := by rw [hxy0, add_zero]
          subst hy_eq; rw [hxy0, evalInBasis_zero, CharTwo.add_self_eq_zero]
        · have hxy_lt : (x + y).natDegree < x.natDegree := by
            have hlt_deg : (x + y).degree < (x.natDegree : WithBot ℕ) := by
              rw [Polynomial.degree_lt_iff_coeff_zero]; intro n hn; rw [coeff_add]
              rcases eq_or_lt_of_le hn with rfl | hn_gt
              · rw [coeff_natDegree_eq_one_of_ne_zero hx0, heq,
                  coeff_natDegree_eq_one_of_ne_zero hy0]; decide
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn_gt,
                  Polynomial.coeff_eq_zero_of_natDegree_lt (heq ▸ hn_gt), add_zero]
            rwa [Polynomial.degree_eq_natDegree hxy0, Nat.cast_lt] at hlt_deg
          rw [evalInBasis_of_ne_zero hw hx0 hxw, evalInBasis_of_ne_zero hw hy0 hyw, ← heq]
          have hsum_sub :
              (x - suffixContinuant w x.natDegree) + (y - suffixContinuant w x.natDegree) =
                x + y := by
            calc (x - suffixContinuant w x.natDegree) + (y - suffixContinuant w x.natDegree)
                = (x + y) -
                    (suffixContinuant w x.natDegree + suffixContinuant w x.natDegree) := by
                  ring
              _ = x + y := by rw [CharTwo.add_self_eq_zero, sub_zero]
          have hx_lt : x - suffixContinuant w x.natDegree = 0 ∨
              (x - suffixContinuant w x.natDegree).natDegree < x.natDegree :=
            natDegree_sub_monic_lt hx0 (monic_suffixContinuant hw x.natDegree)
              (natDegree_suffixContinuant hw (by omega))
          have hy_lt : y - suffixContinuant w x.natDegree = 0 ∨
              (y - suffixContinuant w x.natDegree).natDegree < y.natDegree :=
            natDegree_sub_monic_lt hy0 (monic_suffixContinuant hw x.natDegree)
              (by rw [natDegree_suffixContinuant hw (by omega), heq])
          have hx_sub_deg : (x - suffixContinuant w x.natDegree).natDegree < m := by
            rcases hx_lt with h0 | hlt2
            · simp [h0]; omega
            · omega
          have hy_sub_deg : (y - suffixContinuant w x.natDegree).natDegree < m := by
            rcases hy_lt with h0 | hlt2
            · simp [h0]; omega
            · omega
          have hx_sub_w : (x - suffixContinuant w x.natDegree).natDegree < w.length := by
            rcases hx_lt with h0 | hlt2
            · simp [h0]; omega
            · omega
          have hy_sub_w : (y - suffixContinuant w x.natDegree).natDegree < w.length := by
            rcases hy_lt with h0 | hlt2
            · simp [h0]; omega
            · omega
          rw [add_add_add_comm, ← evalInBasis_add hw hx_sub_deg hy_sub_deg hx_sub_w hy_sub_w,
            hsum_sub]
          have hcancel : (if x.natDegree = 0 then (1 : ZMod 2) else 0) +
              (if x.natDegree = 0 then 1 else 0) = 0 := CharTwo.add_self_eq_zero _
          rw [hcancel, zero_add]
    rcases le_total a.natDegree b.natDegree with hle | hle
    · exact hle_case a b ha hb hle haw hbw
    · rw [add_comm a b, hle_case b a hb ha hle hbw haw, add_comm]

private lemma modByMonic_mul_eq_zero {f : F2Poly} (hf : f.Monic) (q : F2Poly) : (f * q) %ₘ f = 0 :=
  (Polynomial.modByMonic_eq_zero_iff_dvd hf).mpr (dvd_mul_right f q)

private lemma quotient_out_add_modByMonic {f : F2Poly} (hf : f.Monic) (x y : QuotF2 f) :
    (x + y).out %ₘ f = x.out %ₘ f + y.out %ₘ f := by
  have hmod : (x + y).out - (x.out + y.out) ∈ Ideal.span {f} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, Ideal.Quotient.mk_out,
      Ideal.Quotient.mk_out, Ideal.Quotient.mk_out, sub_self]
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmod
  rw [(by linear_combination hq : (x + y).out = x.out + y.out + f * q),
    Polynomial.add_modByMonic, modByMonic_mul_eq_zero hf q, add_zero, Polynomial.add_modByMonic]

private lemma quotient_mk_out_modByMonic {f : F2Poly} (hf : f.Monic) (p : F2Poly) :
    (Ideal.Quotient.mk (Ideal.span {f}) p).out %ₘ f = p %ₘ f := by
  have hmod : (Ideal.Quotient.mk (Ideal.span {f}) p).out - p ∈ Ideal.span {f} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, Ideal.Quotient.mk_out, sub_self]
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmod
  rw [(by linear_combination hq : (Ideal.Quotient.mk (Ideal.span {f}) p).out = p + f * q),
    Polynomial.add_modByMonic, modByMonic_mul_eq_zero hf q, add_zero]

private noncomputable def wordToFunctional {f : F2Poly} (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    {w : List F2Poly} (hw : IsUnitDegWord w) (hwf : GenContFract.continuant w = f) : DualF2 f where
  toFun x := evalInBasis w hw (x.out %ₘ f)
  map_add' x y := by
    have hf1 : f ≠ 1 := by rintro rfl; simp at hd
    have hw_len : w.length = f.natDegree :=
      (natDegree_continuant_of_isUnitDegWord hw).symm.trans (congrArg natDegree hwf)
    rw [quotient_out_add_modByMonic hf x y]
    exact evalInBasis_add hw (m := f.natDegree)
      (Polynomial.natDegree_modByMonic_lt _ hf hf1)
      (Polynomial.natDegree_modByMonic_lt _ hf hf1)
      (hw_len ▸ Polynomial.natDegree_modByMonic_lt _ hf hf1)
      (hw_len ▸ Polynomial.natDegree_modByMonic_lt _ hf hf1)
  map_smul' c x := by
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · have hz : (0 : QuotF2 f).out %ₘ f = 0 := by
        rw [← map_zero (Ideal.Quotient.mk (Ideal.span {f})), quotient_mk_out_modByMonic hf,
          zero_modByMonic]
      simp [hz, evalInBasis_zero]
    · simp

private lemma wordToFunctional_mk {f : F2Poly} (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    {w : List F2Poly} (hw : IsUnitDegWord w) (hwf : GenContFract.continuant w = f) (p : F2Poly) :
    wordToFunctional hf hd hw hwf (Ideal.Quotient.mk (Ideal.span {f}) p) =
      evalInBasis w hw (p %ₘ f) := by
  change evalInBasis w hw ((Ideal.Quotient.mk (Ideal.span {f}) p).out %ₘ f) = _
  rw [quotient_mk_out_modByMonic hf]

private lemma wordToFunctional_suffixContinuant {f : F2Poly} (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    {w : List F2Poly} (hw : IsUnitDegWord w) (hwf : GenContFract.continuant w = f)
    {k : ℕ} (hk : k < f.natDegree) :
    wordToFunctional hf hd hw hwf (Ideal.Quotient.mk (Ideal.span {f}) (suffixContinuant w k)) =
      if k = 0 then 1 else 0 := by
  have hw_len : w.length = f.natDegree :=
    (natDegree_continuant_of_isUnitDegWord hw).symm.trans (congrArg natDegree hwf)
  rw [wordToFunctional_mk]
  have hdeg : (suffixContinuant w k).degree < f.degree := by
    rw [Polynomial.degree_eq_natDegree (monic_suffixContinuant hw k).ne_zero,
      Polynomial.degree_eq_natDegree hf.ne_zero, Nat.cast_lt,
      natDegree_suffixContinuant hw (by omega)]
    exact hk
  rw [(Polynomial.modByMonic_eq_self_iff hf).mpr hdeg]
  exact evalInBasis_suffixContinuant hw (by omega)

private lemma wordToFunctional_orthonormal {f : F2Poly} (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    {w : List F2Poly} (hw : IsUnitDegWord w) (hwf : GenContFract.continuant w = f) :
    ∀ {s i j : ℕ}, i + j ≤ s → i ≤ j → j < f.natDegree →
      wordToFunctional hf hd hw hwf
        (Ideal.Quotient.mk (Ideal.span {f}) (suffixContinuant w i * suffixContinuant w j)) =
        if i = j then 1 else 0 := by
  have hw_len : w.length = f.natDegree :=
    (natDegree_continuant_of_isUnitDegWord hw).symm.trans (congrArg natDegree hwf)
  intro s; induction s with
  | zero =>
    intro i j hij _ hj
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    simpa [suffixContinuant_zero] using wordToFunctional_suffixContinuant hf hd hw hwf hj
  | succ s ih =>
    intro i; induction i with
    | zero =>
      intro j _ _ hj
      rw [suffixContinuant_zero, one_mul, wordToFunctional_suffixContinuant hf hd hw hwf hj]
      by_cases hj0 : j = 0 <;> simp [hj0, eq_comm]
    | succ i ihi =>
      intro j hij hle hj
      set L := wordToFunctional hf hd hw hwf
      set mk := Ideal.Quotient.mk (Ideal.span {f})
      have hrec_i := suffixContinuant_succ (w := w) (k := i) (by omega)
      have hrec_j : suffixContinuant w (j + 1) +
          (if j = 0 then 0 else suffixContinuant w (j - 1)) =
          w[w.length - (j + 1)] * suffixContinuant w j := by
        have h := suffixContinuant_succ (w := w) (k := j) (by omega)
        calc suffixContinuant w (j + 1) + (if j = 0 then 0 else suffixContinuant w (j - 1))
            = (w[w.length - (j + 1)] * suffixContinuant w j +
                (if j = 0 then 0 else suffixContinuant w (j - 1))) +
                (if j = 0 then 0 else suffixContinuant w (j - 1)) := by rw [h]
          _ = w[w.length - (j + 1)] * suffixContinuant w j +
                ((if j = 0 then 0 else suffixContinuant w (j - 1)) +
                  (if j = 0 then 0 else suffixContinuant w (j - 1))) := add_assoc _ _ _
          _ = w[w.length - (j + 1)] * suffixContinuant w j := by
              rw [CharTwo.add_self_eq_zero, add_zero]
      have hdiff_const : w[w.length - (i + 1)] - w[w.length - (j + 1)] = 0 ∨
          w[w.length - (i + 1)] - w[w.length - (j + 1)] = 1 := by
        rcases (isUnitDegWord_def _).mp hw _ (List.getElem_mem _) with h1 | h1 <;>
          rcases (isUnitDegWord_def _).mp hw _ (List.getElem_mem _) with h2 | h2
        · left; rw [h1, h2, sub_self]
        · right; rw [h1, h2, sub_add_cancel_left, CharTwo.neg_eq]
        · right; rw [h1, h2]; ring
        · left; rw [h1, h2, sub_self]
      set δ : F2Poly := w[w.length - (i + 1)] - w[w.length - (j + 1)]
      have hprod : suffixContinuant w (i + 1) * suffixContinuant w j =
          suffixContinuant w i * suffixContinuant w (j + 1) +
            (if j = 0 then 0 else suffixContinuant w i * suffixContinuant w (j - 1)) +
            δ * (suffixContinuant w i * suffixContinuant w j) +
            (if i = 0 then 0 else suffixContinuant w (i - 1) * suffixContinuant w j) := by
        have ha_rel : w[w.length - (i + 1)] = w[w.length - (j + 1)] + δ := by dsimp only [δ]; ring
        calc suffixContinuant w (i + 1) * suffixContinuant w j
            = (w[w.length - (i + 1)] * suffixContinuant w i +
                (if i = 0 then 0 else suffixContinuant w (i - 1))) * suffixContinuant w j := by
              rw [hrec_i]
          _ = suffixContinuant w i * (w[w.length - (j + 1)] * suffixContinuant w j) +
                δ * (suffixContinuant w i * suffixContinuant w j) +
                (if i = 0 then 0 else suffixContinuant w (i - 1) * suffixContinuant w j) := by
              rw [ha_rel]; split_ifs <;> ring
          _ = _ := by rw [← hrec_j]; split_ifs <;> ring
      simp only [hprod, map_add]
      have ht1 : L (mk (suffixContinuant w i * suffixContinuant w (j + 1))) = 0 := by
        by_cases hj_top : j + 1 = f.natDegree
        · have heq : suffixContinuant w f.natDegree = f := by
            rw [← hw_len, suffixContinuant_length, hwf]
          rw [hj_top, map_mul mk, heq,
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f),
            mul_zero, map_zero]
        · rw [ihi (by omega) (by omega) (by omega), ite_eq_right_iff.mpr (by omega)]
      have ht2 : L (mk (if j = 0 then 0 else suffixContinuant w i * suffixContinuant w (j - 1))) =
          if i + 1 = j then 1 else 0 := by
        by_cases hj0 : j = 0
        · omega
        · simp only [hj0, ↓reduceIte]
          rw [ih (by omega) (by omega) (by omega)]
          by_cases hij_eq : i + 1 = j <;> simp [hij_eq, (by omega : i = j - 1 ↔ i + 1 = j)]
      have ht3 : L (mk (δ * (suffixContinuant w i * suffixContinuant w j))) = 0 := by
        rcases hdiff_const with hδ0 | hδ1
        · simp [hδ0]
        · rw [hδ1, one_mul, ih (by omega) (by omega) hj,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      have ht4 :
          L (mk (if i = 0 then 0 else suffixContinuant w (i - 1) * suffixContinuant w j)) = 0 := by
        by_cases hi0 : i = 0
        · simp [hi0]
        · simp only [hi0, ↓reduceIte]
          rw [ih (by omega) (by omega) hj, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      rw [ht1, ht2, ht3, ht4]; simp

private lemma wordToFunctional_isOrthoFunctional {f : F2Poly} (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    {w : List F2Poly} (hw : IsUnitDegWord w) (hwf : GenContFract.continuant w = f) :
    IsOrthoFunctional f (wordToFunctional hf hd hw hwf) := by
  have hw_len : w.length = f.natDegree :=
    (natDegree_continuant_of_isUnitDegWord hw).symm.trans (congrArg natDegree hwf)
  set L := wordToFunctional hf hd hw hwf
  set mk := Ideal.Quotient.mk (Ideal.span {f})
  refine ⟨by
    simpa [suffixContinuant_zero] using wordToFunctional_suffixContinuant hf hd hw hwf hd, ?_⟩
  let φ : F2Poly →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun u ↦ L (mk ((X ^ 2 + X) * u ^ 2 + u))
      map_add' := fun u1 u2 ↦ by
        have : (X ^ 2 + X) * (u1 + u2) ^ 2 + (u1 + u2) =
            ((X ^ 2 + X) * u1 ^ 2 + u1) + ((X ^ 2 + X) * u2 ^ 2 + u2) := by
          rw [f2Poly_add_sq]; ring
        rw [this, map_add, map_add]
      map_smul' := fun c u ↦ by rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp }
  intro u hudeg
  refine vanish_of_vanish_on_monicSeq φ (suffixContinuant w) (N := f.natDegree - 1)
    (fun s _ ↦ monic_suffixContinuant hw s)
    (fun s hs ↦ natDegree_suffixContinuant hw (by omega)) ?_ (by omega)
  intro k hk_lt
  change L (mk ((X ^ 2 + X) * suffixContinuant w k ^ 2 + suffixContinuant w k)) = 0
  have hchar : (w[w.length - (k + 1)]) ^ 2 + w[w.length - (k + 1)] = X ^ 2 + X := by
    rcases (isUnitDegWord_def _).mp hw _ (List.getElem_mem _) with h | h <;> rw [h]
    exact X_add_one_sq_add
  have hrec_k : suffixContinuant w (k + 1) + (if k = 0 then 0 else suffixContinuant w (k - 1)) =
      w[w.length - (k + 1)] * suffixContinuant w k := by
    have h := suffixContinuant_succ (w := w) (k := k) (by omega)
    calc suffixContinuant w (k + 1) + (if k = 0 then 0 else suffixContinuant w (k - 1))
        = (w[w.length - (k + 1)] * suffixContinuant w k +
            (if k = 0 then 0 else suffixContinuant w (k - 1))) +
            (if k = 0 then 0 else suffixContinuant w (k - 1)) := by rw [h]
      _ = w[w.length - (k + 1)] * suffixContinuant w k +
            ((if k = 0 then 0 else suffixContinuant w (k - 1)) +
              (if k = 0 then 0 else suffixContinuant w (k - 1))) := add_assoc _ _ _
      _ = w[w.length - (k + 1)] * suffixContinuant w k := by
          rw [CharTwo.add_self_eq_zero, add_zero]
  have hid : (X ^ 2 + X) * suffixContinuant w k ^ 2 + suffixContinuant w k =
      suffixContinuant w (k + 1) * suffixContinuant w (k + 1) +
        (if k = 0 then 0 else suffixContinuant w (k - 1) * suffixContinuant w (k - 1)) +
        suffixContinuant w k * suffixContinuant w (k + 1) +
        (if k = 0 then 0 else suffixContinuant w (k - 1) * suffixContinuant w k) +
        suffixContinuant w k := by
    have hsq : (suffixContinuant w (k + 1) +
        (if k = 0 then 0 else suffixContinuant w (k - 1))) ^ 2 =
        w[w.length - (k + 1)] ^ 2 * suffixContinuant w k ^ 2 := by rw [hrec_k]; ring
    have hmul : (suffixContinuant w (k + 1) + (if k = 0 then 0 else suffixContinuant w (k - 1))) *
        suffixContinuant w k = w[w.length - (k + 1)] * suffixContinuant w k ^ 2 := by
      rw [hrec_k]; ring
    calc (X ^ 2 + X) * suffixContinuant w k ^ 2 + suffixContinuant w k
        = (w[w.length - (k + 1)] ^ 2 + w[w.length - (k + 1)]) * suffixContinuant w k ^ 2 +
            suffixContinuant w k := by rw [hchar]
      _ = (suffixContinuant w (k + 1) + (if k = 0 then 0 else suffixContinuant w (k - 1))) ^ 2 +
          (suffixContinuant w (k + 1) + (if k = 0 then 0 else suffixContinuant w (k - 1))) *
            suffixContinuant w k + suffixContinuant w k := by rw [hsq, hmul]; ring
      _ = _ := by rw [f2Poly_add_sq]; split_ifs <;> ring
  simp only [hid, map_add]
  have h1 := wordToFunctional_orthonormal hf hd hw hwf (le_refl _) (le_refl (k + 1)) (by omega)
  have h2 : L (mk (if k = 0 then 0 else suffixContinuant w (k - 1) * suffixContinuant w (k - 1))) =
      if k = 0 then 0 else 1 := by
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte]
      rw [wordToFunctional_orthonormal hf hd hw hwf (le_refl _) (le_refl (k - 1)) (by omega)]
      simp only [↓reduceIte]
  have h3 := wordToFunctional_orthonormal hf hd hw hwf (le_refl _) (by omega : k ≤ k + 1) (by omega)
  have h4 :
      L (mk (if k = 0 then 0 else suffixContinuant w (k - 1) * suffixContinuant w k)) = 0 := by
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte]
      rw [wordToFunctional_orthonormal hf hd hw hwf (le_refl _) (by omega : k - 1 ≤ k) (by omega),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  have h5 := wordToFunctional_suffixContinuant hf hd hw hwf (by omega : k < f.natDegree)
  have hne : k ≠ k + 1 := by omega
  rw [h1, h2, h3, h4, h5]
  by_cases hk0 : k = 0 <;> simp only [hk0, hne, ↓reduceIte] <;> decide

private lemma continuant_tail_eq_suffixContinuant {w : List F2Poly} {d : ℕ}
    (hlen : w.length = d) (hd : 1 ≤ d) :
    GenContFract.continuant w.tail = suffixContinuant w (d - 1) := by
  have hdrop : w.drop (w.length - (d - 1)) = w.tail := by
    rw [(by omega : w.length - (d - 1) = 1)]
    cases w with
    | nil => simp at hlen; omega
    | cons a rest => simp
  rw [suffixContinuant, hdrop, GenContFract.continuant_reverse]

private lemma wordToFunctional_injective {f : F2Poly} (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    {w₁ w₂ : List F2Poly} (hw₁ : IsUnitDegWord w₁) (hw₂ : IsUnitDegWord w₂)
    (hwf₁ : GenContFract.continuant w₁ = f) (hwf₂ : GenContFract.continuant w₂ = f)
    (hL : wordToFunctional hf hd hw₁ hwf₁ = wordToFunctional hf hd hw₂ hwf₂) : w₁ = w₂ := by
  have hw1_len : w₁.length = f.natDegree :=
    (natDegree_continuant_of_isUnitDegWord hw₁).symm.trans (congrArg natDegree hwf₁)
  have hw2_len : w₂.length = f.natDegree :=
    (natDegree_continuant_of_isUnitDegWord hw₂).symm.trans (congrArg natDegree hwf₂)
  set L := wordToFunctional hf hd hw₁ hwf₁
  set mk := Ideal.Quotient.mk (Ideal.span {f})
  have hP_eq : ∀ k < f.natDegree, suffixContinuant w₁ k = suffixContinuant w₂ k := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; by_contra hne
      set diff := suffixContinuant w₁ k - suffixContinuant w₂ k
      have hdiff0 : diff ≠ 0 := sub_ne_zero.mpr hne
      have hdiff_deg : diff.natDegree < k := by
        rcases natDegree_sub_monic_lt (monic_suffixContinuant hw₁ k).ne_zero
            (monic_suffixContinuant hw₂ k)
            ((natDegree_suffixContinuant hw₂ (by omega)).trans
              (natDegree_suffixContinuant hw₁ (by omega)).symm) with h0 | hlt
        · exact absurd h0 hdiff0
        · rwa [natDegree_suffixContinuant hw₁ (by omega)] at hlt
      have horth_all : ∀ j < k, L (mk (diff * suffixContinuant w₁ j)) = 0 := by
        intro j hj
        have h1 := wordToFunctional_orthonormal hf hd hw₁ hwf₁ (le_refl _) (by omega : j ≤ k) hk
        rw [mul_comm, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))] at h1
        have h2 := wordToFunctional_orthonormal hf hd hw₂ hwf₂ (le_refl _) (by omega : j ≤ k) hk
        rw [mul_comm, ← ih j hj (by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
          at h2
        have h2' : L (mk (suffixContinuant w₂ k * suffixContinuant w₁ j)) = 0 := by
          simpa [L, hL] using h2
        rw [(by dsimp only [diff]; ring :
            diff * suffixContinuant w₁ j =
              suffixContinuant w₁ k * suffixContinuant w₁ j -
                suffixContinuant w₂ k * suffixContinuant w₁ j),
          map_sub, map_sub, h1, h2', sub_self]
      have hortho1 : ∀ i < k, ∀ j < k,
          L (mk (suffixContinuant w₁ i * suffixContinuant w₁ j)) = if i = j then 1 else 0 := by
        intro i hi j hj; rcases le_or_gt i j with hij | hji
        · exact wordToFunctional_orthonormal hf hd hw₁ hwf₁ (le_refl _) hij (by omega)
        · rw [mul_comm,
            wordToFunctional_orthonormal hf hd hw₁ hwf₁ (le_refl _) (by omega) (by omega)]
          simp only [Nat.ne_of_gt hji, Nat.ne_of_lt hji, ↓reduceIte]
      exact hdiff0 (eq_zero_of_ortho_on_monicSeq L (suffixContinuant w₁)
        (fun s _ ↦ monic_suffixContinuant hw₁ s)
        (fun s hs ↦ natDegree_suffixContinuant hw₁ (by omega))
        hortho1 hdiff_deg horth_all)
  have hkt : GenContFract.continuant w₁.tail = GenContFract.continuant w₂.tail := by
    rw [continuant_tail_eq_suffixContinuant hw1_len hd,
      continuant_tail_eq_suffixContinuant hw2_len hd]
    exact hP_eq (f.natDegree - 1) (by omega)
  exact eq_of_continuant_eq_of_isUnitDegWord hw₁ hw₂ (hwf₁.trans hwf₂.symm) hkt

/-- The monic orthogonal polynomial sequence `Q_k` associated with a functional `L : DualF2 f`. -/
noncomputable def orthoPolySeq {f : F2Poly} (L : DualF2 f) : ℕ → F2Poly
  | 0 => 1
  | 1 => X + C (L (Ideal.Quotient.mk (Ideal.span {f}) X))
  | k + 2 =>
    let Qk1 := orthoPolySeq L (k + 1)
    let Qk := orthoPolySeq L k
    let α := L (Ideal.Quotient.mk (Ideal.span {f}) (X * Qk1 * Qk1))
    (X + C α) * Qk1 + Qk

/-- `orthoPolySeq L 0 = 1`. -/
@[simp, grind =]
theorem orthoPolySeq_zero {f : F2Poly} (L : DualF2 f) : orthoPolySeq L 0 = 1 := by
  unfold orthoPolySeq; rfl

/-- `orthoPolySeq L 1 = X + C (L (Ideal.Quotient.mk (Ideal.span {f}) X))`. -/
@[simp, grind =]
theorem orthoPolySeq_one {f : F2Poly} (L : DualF2 f) :
    orthoPolySeq L 1 = X + C (L (Ideal.Quotient.mk (Ideal.span {f}) X)) := by
  unfold orthoPolySeq; rfl

/-- Three-term recurrence for `orthoPolySeq L (k + 2)`. -/
@[simp, grind =]
theorem orthoPolySeq_succ_succ {f : F2Poly} (L : DualF2 f) (k : ℕ) :
    orthoPolySeq L (k + 2) =
      (X + C (L (Ideal.Quotient.mk (Ideal.span {f})
        (X * orthoPolySeq L (k + 1) * orthoPolySeq L (k + 1))))) *
        orthoPolySeq L (k + 1) + orthoPolySeq L k := by
  conv_lhs => unfold orthoPolySeq

/-- Every `orthoPolySeq L k` is monic of degree `k`. -/
theorem orthoPolySeq_monic_and_deg {f : F2Poly} (L : DualF2 f) :
    ∀ k : ℕ, (orthoPolySeq L k).Monic ∧ (orthoPolySeq L k).natDegree = k
  | 0 => ⟨monic_one, natDegree_one⟩
  | 1 => by simp only [orthoPolySeq]; exact monic_and_natDegree_X_add_C _
  | k + 2 => by
    obtain ⟨hm1, hd1⟩ := orthoPolySeq_monic_and_deg L (k + 1)
    obtain ⟨hm0, hd0⟩ := orthoPolySeq_monic_and_deg L k
    simp only [orthoPolySeq]
    set α := L (Ideal.Quotient.mk (Ideal.span {f})
      (X * orthoPolySeq L (k + 1) * orthoPolySeq L (k + 1)))
    have hlin := monic_and_natDegree_X_add_C α
    have hmul_mon : ((X + C α) * orthoPolySeq L (k + 1)).Monic := hlin.1.mul hm1
    have hmul_deg : ((X + C α) * orthoPolySeq L (k + 1)).natDegree = k + 2 := by
      rw [hlin.1.natDegree_mul hm1, hlin.2, hd1]; omega
    have hlt : (orthoPolySeq L k).degree < ((X + C α) * orthoPolySeq L (k + 1)).degree := by
      rw [Polynomial.degree_eq_natDegree hm0.ne_zero,
        Polynomial.degree_eq_natDegree hmul_mon.ne_zero, Nat.cast_lt]
      omega
    refine ⟨hmul_mon.add_of_left hlt, ?_⟩
    rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hlt),
      hmul_deg]

private lemma mk_mul_right_eq_zero (g a : F2Poly) :
    Ideal.Quotient.mk (Ideal.span {g}) (g * a) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨a, rfl⟩)

/-- Orthonormality of `orthoPolySeq L` under `L` when `IsOrthoFunctional f L`, valid for all
`i ≤ j ≤ k ≤ f.natDegree` with `i < f.natDegree`. -/
theorem orthoPolySeq_orthonormal {f : F2Poly} {L : DualF2 f}
    (hL : IsOrthoFunctional f L) :
    ∀ {k i j : ℕ}, k ≤ f.natDegree → i ≤ j → j ≤ k → i < f.natDegree →
      L (Ideal.Quotient.mk (Ideal.span {f}) (orthoPolySeq L i * orthoPolySeq L j)) =
        if i = j then 1 else 0 := by
  set mk := Ideal.Quotient.mk (Ideal.span {f})
  intro k; induction k with
  | zero =>
    intro i j _ _ hj hi
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    simpa [orthoPolySeq] using hL.1
  | succ k ih =>
    intro i j hkd hij hj hi
    by_cases hjk : j ≤ k
    · exact ih (by omega) hij hjk hi
    obtain rfl : j = k + 1 := by omega
    have hQ_orth_prev : ∀ r ≤ k, L (mk (orthoPolySeq L (k + 1) * orthoPolySeq L r)) = 0 := by
      intro r hr
      rcases eq_or_ne k 0 with rfl | hk0
      · obtain rfl : r = 0 := by omega
        set c := L (mk X)
        have hQ1 : orthoPolySeq L 1 * orthoPolySeq L 0 = X + C c := by simp [orthoPolySeq, c, mk]
        rw [hQ1]
        rcases zmod2_eq_zero_or_one c with hc0 | hc1
        · simp [hc0, c]
        · have h1 : L (mk (X + 1)) = L (mk X) + L 1 := by
            rw [map_add, map_add, map_one]
          rw [hc1, map_one, h1, hL.1]; change c + 1 = 0; rw [hc1]; decide
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        set Q1 := orthoPolySeq L (m + 1)
        set Q0 := orthoPolySeq L m
        set α := L (mk (X * Q1 * Q1))
        have hQ2 : orthoPolySeq L (m + 2) = (X + C α) * Q1 + Q0 := rfl
        have hCα : ∀ p : F2Poly, L (mk (C α * p)) = α * L (mk p) := fun p ↦ by
          rcases zmod2_eq_zero_or_one α with h0 | h1
          · simp [h0]
          · simp [h1]
        let ψQ1 : F2Poly →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun p ↦ L (mk (Q1 * p))
            map_add' := fun p1 p2 ↦ by
              have : Q1 * (p1 + p2) = Q1 * p1 + Q1 * p2 := by ring
              rw [this, map_add, map_add]
            map_smul' := fun c p ↦ by rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp }
        have hψQ1_vanish : ∀ {p : F2Poly}, p.natDegree ≤ m → L (mk (Q1 * p)) = 0 := fun hpm ↦
          vanish_of_vanish_on_monicSeq ψQ1 (orthoPolySeq L) (N := m + 1)
            (fun s _ ↦ (orthoPolySeq_monic_and_deg L s).1)
            (fun s _ ↦ (orthoPolySeq_monic_and_deg L s).2)
            (fun s hs ↦ by
              change L (mk (Q1 * orthoPolySeq L s)) = 0
              rw [mul_comm, ih (by omega) (by omega) (le_refl (m + 1)) (by omega),
                ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))])
            (by omega)
        rcases lt_or_eq_of_le hr with hr_lt | rfl
        · have hr_le_m : r ≤ m := Nat.lt_succ_iff.mp hr_lt
          rcases lt_or_eq_of_le hr_le_m with hr_lt2 | hrm
          · have hdeg_XQr : (X * orthoPolySeq L r).natDegree ≤ m :=
              (Polynomial.natDegree_mul_le).trans (by
                rw [natDegree_X, (orthoPolySeq_monic_and_deg L r).2]; omega)
            have h2 : L (mk (Q1 * orthoPolySeq L r)) = 0 :=
              hψQ1_vanish (by rw [(orthoPolySeq_monic_and_deg L r).2]; omega)
            have h3 : L (mk (Q0 * orthoPolySeq L r)) = 0 := by
              rw [mul_comm, ih (by omega) (by omega : r ≤ m) (by omega) (by omega),
                ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
            have hexp : orthoPolySeq L (m + 2) * orthoPolySeq L r =
                Q1 * (X * orthoPolySeq L r) + C α * (Q1 * orthoPolySeq L r) +
                  Q0 * orthoPolySeq L r := by rw [hQ2]; ring
            rw [hexp, map_add, map_add, map_add, map_add]
            rw [hψQ1_vanish hdeg_XQr, hCα, h2, h3]; ring
          · have hdiff_deg : (X * Q0 - Q1).natDegree ≤ m := by
              have hXQ0_mon : (X * Q0).Monic := monic_X.mul (orthoPolySeq_monic_and_deg L m).1
              have hXQ0_deg : (X * Q0).natDegree = m + 1 := by
                rw [monic_X.natDegree_mul (orthoPolySeq_monic_and_deg L m).1, natDegree_X,
                  (orthoPolySeq_monic_and_deg L m).2]; omega
              rcases natDegree_sub_monic_lt hXQ0_mon.ne_zero
                  (orthoPolySeq_monic_and_deg L (m + 1)).1
                  ((orthoPolySeq_monic_and_deg L (m + 1)).2.trans hXQ0_deg.symm) with h0 | hlt
              · change X * Q0 - Q1 = 0 at h0; rw [h0, natDegree_zero]; exact Nat.zero_le m
              · change (X * Q0 - Q1).natDegree < (X * Q0).natDegree at hlt
                rw [hXQ0_deg] at hlt; omega
            have hQ1Q1 := ih (by omega) (le_refl (m + 1)) (le_refl (m + 1)) (by omega)
            simp only [↓reduceIte] at hQ1Q1
            have hQ0Q0 := ih (by omega) (le_refl m) (by omega) (by omega)
            simp only [↓reduceIte] at hQ0Q0
            have hQ1Q0 : L (mk (Q1 * Q0)) = 0 := by
              have h := ih (by omega) (by omega : m ≤ m + 1) (le_refl (m + 1)) (by omega)
              rw [ite_eq_right_iff.mpr (fun hne ↦ absurd hne (by omega))] at h
              change L (mk (Q0 * Q1)) = 0 at h
              rwa [mul_comm] at h
            have hexp : orthoPolySeq L (m + 2) * Q0 =
                Q1 * Q1 + Q1 * (X * Q0 - Q1) + C α * (Q1 * Q0) + Q0 * Q0 := by rw [hQ2]; ring
            rw [hrm]
            change L (mk (orthoPolySeq L (m + 2) * Q0)) = 0
            rw [hexp, map_add, map_add, map_add, map_add, map_add, map_add]
            rw [hQ1Q1, hψQ1_vanish hdiff_deg, hCα, hQ1Q0, hQ0Q0, mul_zero, add_zero, add_zero]
            decide
        · have hQ1Q1 := ih (by omega) (le_refl (m + 1)) (le_refl (m + 1)) (by omega)
          simp only [↓reduceIte] at hQ1Q1
          have hQ0Q1 := ih (by omega) (by omega : m ≤ m + 1) (le_refl (m + 1)) (by omega)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))] at hQ0Q1
          have hexp : orthoPolySeq L (m + 2) * Q1 =
              X * Q1 * Q1 + C α * (Q1 * Q1) + Q0 * Q1 := by rw [hQ2]; ring
          rw [hexp, map_add, map_add, map_add, map_add]
          rw [hCα, hQ1Q1, hQ0Q1]; change α + α * 1 + 0 = 0
          rw [mul_one, add_zero]
          exact CharTwo.add_self_eq_zero α
    by_cases hik : i ≤ k
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_comm]; exact hQ_orth_prev i hik
    obtain rfl : i = k + 1 := by omega
    simp only [↓reduceIte]
    have hk_deg : (orthoPolySeq L k).natDegree + 2 ≤ f.natDegree := by
      rw [(orthoPolySeq_monic_and_deg L k).2]; omega
    have hortho_k : L (mk ((X ^ 2 + X) * orthoPolySeq L k ^ 2 + orthoPolySeq L k)) = 0 :=
      hL.2 _ hk_deg
    have hQk_orth : L (mk (orthoPolySeq L k)) = if k = 0 then 1 else 0 := by
      have h := ih (by omega) (Nat.zero_le k) (le_refl k) (by omega)
      simpa [orthoPolySeq, eq_comm] using h
    rcases eq_or_ne k 0 with rfl | hk0
    · set c := L (mk X)
      have hsq : orthoPolySeq L 1 * orthoPolySeq L 1 =
          ((X ^ 2 + X) * 1 ^ 2 + 1) + (X + 1 + C (c ^ 2)) := by
        change (X + C c) * (X + C c) = _
        rw [← sq, f2Poly_add_sq, ← map_pow]
        have hring : ((X ^ 2 + X) * 1 ^ 2 + 1) + (X + 1 + C (c ^ 2)) =
            X ^ 2 + (X + X) + (1 + 1) + C (c ^ 2) := by ring
        rw [hring, CharTwo.add_self_eq_zero X, CharTwo.add_self_eq_zero (1 : F2Poly),
          add_zero, add_zero]
      have hlin1 : L (mk (X + 1 + C (c ^ 2))) = 1 := by
        have h1 : L (mk (X + 1)) = L (mk X) + L 1 := by rw [map_add, map_add, map_one]
        rw [map_add, map_add, h1, hL.1]
        have hc_def : L (mk X) = c := rfl
        have hC1 : L (mk (C (1 : ZMod 2))) = 1 := by simpa using hL.1
        rcases zmod2_eq_zero_or_one c with hc0 | hc1
        · rw [hc_def, hc0, zero_pow (by decide : 2 ≠ 0), map_zero, map_zero, map_zero,
            zero_add, add_zero]
        · change L (mk X) + 1 + L (mk (C (c ^ 2))) = 1
          rw [hc_def, hc1, one_pow, hC1]; decide
      have h0 : L (mk ((X ^ 2 + X) * 1 ^ 2 + 1)) = 0 := by simpa [orthoPolySeq] using hortho_k
      rw [hsq, map_add, map_add, h0, hlin1, zero_add]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      set Qk1 := orthoPolySeq L (m + 2)
      set Qk := orthoPolySeq L (m + 1)
      set Qm := orthoPolySeq L m
      set α := L (mk (X * Qk * Qk))
      have hrec : Qk1 + Qm = (X + C α) * Qk := by
        calc Qk1 + Qm = ((X + C α) * Qk + Qm) + Qm := rfl
          _ = (X + C α) * Qk + (Qm + Qm) := add_assoc _ _ _
          _ = (X + C α) * Qk := by rw [CharTwo.add_self_eq_zero, add_zero]
      have hchar : (X + C α) ^ 2 + (X + C α) = X ^ 2 + X := by
        rcases zmod2_eq_zero_or_one α with h0 | h1
        · simp [h0]
        · simp [h1, X_add_one_sq_add]
      have hid : Qk1 * Qk1 + Qm * Qm + Qk1 * Qk + Qm * Qk = (X ^ 2 + X) * Qk ^ 2 := by
        have hsq : Qk1 * Qk1 + Qm * Qm = (X + C α) ^ 2 * Qk ^ 2 := by
          rw [← sq, ← sq, ← f2Poly_add_sq, hrec, mul_pow]
        have hmul : Qk1 * Qk + Qm * Qk = (X + C α) * Qk ^ 2 := by
          calc Qk1 * Qk + Qm * Qk = (Qk1 + Qm) * Qk := by ring
            _ = (X + C α) * Qk * Qk := by rw [hrec]
            _ = (X + C α) * Qk ^ 2 := by ring
        calc Qk1 * Qk1 + Qm * Qm + Qk1 * Qk + Qm * Qk
            = (Qk1 * Qk1 + Qm * Qm) + (Qk1 * Qk + Qm * Qk) := by ring
          _ = ((X + C α) ^ 2 + (X + C α)) * Qk ^ 2 := by rw [hsq, hmul]; ring
          _ = (X ^ 2 + X) * Qk ^ 2 := by rw [hchar]
      have hsum : L (mk (Qk1 * Qk1)) + L (mk (Qm * Qm)) + L (mk (Qk1 * Qk)) + L (mk (Qm * Qk)) =
          L (mk Qk) := by
        have hortho' : L (mk ((X ^ 2 + X) * Qk ^ 2)) + L (mk Qk) = 0 := by
          have := hortho_k
          rw [map_add, map_add] at this
          exact this
        simp only [← map_add, hid]
        exact (zmod2_add_eq_zero_iff _ _).mp hortho'
      have hQmQm := ih (by omega) (le_refl m) (by omega) (by omega)
      simp only [↓reduceIte] at hQmQm
      have hQk1Qk := hQ_orth_prev (m + 1) (le_refl (m + 1))
      have hQmQk := ih (by omega) (by omega : m ≤ m + 1) (le_refl (m + 1)) (by omega)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))] at hQmQk
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))] at hQk_orth
      change L (mk (Qk1 * Qk1)) + L (mk (Qm * Qm)) + L (mk (Qk1 * Qk)) + L (mk (Qm * Qk)) =
        L (mk Qk) at hsum
      have hQmQm' : L (mk (Qm * Qm)) = 1 := hQmQm
      have hQk1Qk' : L (mk (Qk1 * Qk)) = 0 := hQk1Qk
      have hQmQk' : L (mk (Qm * Qk)) = 0 := hQmQk
      have hQk' : L (mk Qk) = 0 := hQk_orth
      rw [hQmQm', hQk1Qk', hQmQk', hQk'] at hsum
      exact (zmod2_add_eq_zero_iff _ _).mp (by simpa using hsum)

/-- For monic `f` of degree `d ≥ 1` and orthogonal functional `L`, the degree-`d` orthogonal
polynomial `orthoPolySeq L f.natDegree` equals `f`. -/
theorem orthoPolySeq_degree_eq_self {f : F2Poly} (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    {L : DualF2 f} (hL : IsOrthoFunctional f L) : orthoPolySeq L f.natDegree = f := by
  set d := f.natDegree; set mk := Ideal.Quotient.mk (Ideal.span {f})
  have hortho_all : ∀ i < d, ∀ j < d,
      L (mk (orthoPolySeq L i * orthoPolySeq L j)) = if i = j then 1 else 0 := by
    intro i hi j hj; rcases le_or_gt i j with hij | hji
    · exact orthoPolySeq_orthonormal (k := d) hL (le_refl d) hij (by omega) hi
    · rw [mul_comm, orthoPolySeq_orthonormal (k := d) hL (le_refl d) (by omega) (by omega) hj]
      simp only [Nat.ne_of_gt hji, Nat.ne_of_lt hji, ↓reduceIte]
  set diff := orthoPolySeq L d - f
  have hdiff_lt : diff.natDegree < d := by
    rcases natDegree_sub_monic_lt (orthoPolySeq_monic_and_deg L d).1.ne_zero hf
        (orthoPolySeq_monic_and_deg L d).2.symm with h0 | hlt
    · change diff = 0 at h0; rw [h0, natDegree_zero]; exact hd
    · rwa [(orthoPolySeq_monic_and_deg L d).2] at hlt
  have horth_d : ∀ j < d, L (mk (diff * orthoPolySeq L j)) = 0 := by
    intro j hj
    have h1 := orthoPolySeq_orthonormal hL (le_refl d) (by omega : j ≤ d) (le_refl d) hj
    rw [mul_comm, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))] at h1
    rw [(by dsimp only [diff]; ring :
        diff * orthoPolySeq L j = orthoPolySeq L d * orthoPolySeq L j - f * orthoPolySeq L j),
      map_sub, map_sub, h1, mk_mul_right_eq_zero, map_zero, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_ortho_on_monicSeq L (orthoPolySeq L)
    (fun s _ ↦ (orthoPolySeq_monic_and_deg L s).1)
    (fun s _ ↦ (orthoPolySeq_monic_and_deg L s).2) hortho_all hdiff_lt horth_d)

set_option maxHeartbeats 800000 in
-- Induction and `simp` over `List.reverse` and `orthoPolySeq` exceed default heartbeats
private lemma orthoPolySeq_surjective {f : F2Poly} (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    {L : DualF2 f} (hL : IsOrthoFunctional f L) :
    ∃ w : List F2Poly,
      ∃ hwS : w ∈ (unitDegWords f.natDegree).filter (fun w ↦ GenContFract.continuant w = f),
        wordToFunctional hf hd (mem_unitDegWords_iff.mp (Finset.mem_filter.mp hwS).1).1
          (Finset.mem_filter.mp hwS).2 = L := by
  set d := f.natDegree; set mk := Ideal.Quotient.mk (Ideal.span {f})
  let α : ℕ → ZMod 2 := fun k ↦
    if k = 0 then L (mk X) else L (mk (X * orthoPolySeq L k * orthoPolySeq L k))
  let w : List F2Poly := (List.range d).reverse.map (fun k ↦ X + C (α k))
  have hw_len : w.length = d := by simp [w]
  have hw_unit : IsUnitDegWord w := by
    rw [isUnitDegWord_def]
    intro a ha; rcases List.mem_map.mp ha with ⟨k, _, rfl⟩
    rcases zmod2_eq_zero_or_one (α k) with hc0 | hc1
    · left; simp [hc0]
    · right; simp [hc1]
  have hQ_eq_suffix : ∀ k ≤ d, orthoPolySeq L k = suffixContinuant w k := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; rcases k with _ | _ | k
      · simp [orthoPolySeq_zero, suffixContinuant_zero]
      · have hw_elem : w[w.length - 1] = X + C (α 0) := by
          simp [w, List.getElem_reverse]
        rw [suffixContinuant_one (by omega), hw_elem, orthoPolySeq_one]
        simp only [α, ↓reduceIte, mk]
      · have hw_elem : w[w.length - (k + 2)] = X + C (α (k + 1)) := by
          simp only [w, List.length_map, List.length_reverse, List.length_range,
            List.getElem_map, List.getElem_reverse, List.getElem_range]
          congr 3; omega
        rw [suffixContinuant_succ_succ (by omega), hw_elem,
          ← ih (k + 1) (by omega) (by omega), ← ih k (by omega) (by omega),
          orthoPolySeq_succ_succ]
        simp only [α, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mk]
  have hwf : GenContFract.continuant w = f := by
    rw [← suffixContinuant_length, hw_len, ← hQ_eq_suffix d (le_refl d)]
    exact orthoPolySeq_degree_eq_self hf hd hL
  refine ⟨w, Finset.mem_filter.mpr ⟨mem_unitDegWords_iff.mpr ⟨hw_unit, hw_len⟩, hwf⟩, ?_⟩
  ext x; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hL_basis : ∀ k < d,
      wordToFunctional hf hd hw_unit hwf (mk (orthoPolySeq L k)) = L (mk (orthoPolySeq L k)) := by
    intro k hk; rw [hQ_eq_suffix k (by omega)]
    change wordToFunctional hf hd hw_unit hwf
      (Ideal.Quotient.mk (Ideal.span {f}) (suffixContinuant w k)) = _
    rw [wordToFunctional_suffixContinuant hf hd hw_unit hwf hk]
    have h1 := orthoPolySeq_orthonormal hL (le_refl d) (Nat.zero_le k) (by omega) (by omega)
    change L (mk (orthoPolySeq L 0 * orthoPolySeq L k)) = _ at h1
    have h0 : orthoPolySeq L 0 = 1 := rfl
    rw [h0, one_mul, hQ_eq_suffix k (by omega)] at h1
    simpa [eq_comm] using h1.symm
  let ψdiff : F2Poly →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun q ↦ wordToFunctional hf hd hw_unit hwf (mk q) - L (mk q)
      map_add' := fun q1 q2 ↦ by simp only [map_add]; ring
      map_smul' := fun c q ↦ by rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp }
  have hf1 : f ≠ 1 := by rintro rfl; simp [d] at hd
  have hmod_eq : mk p = mk (p %ₘ f) := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨p /ₘ f, by have hdiv := Polynomial.modByMonic_add_div p f; linear_combination -hdiv⟩
  rw [hmod_eq]
  exact sub_eq_zero.mp (vanish_of_vanish_on_monicSeq ψdiff (orthoPolySeq L)
    (fun s _ ↦ (orthoPolySeq_monic_and_deg L s).1)
    (fun s _ ↦ (orthoPolySeq_monic_and_deg L s).2)
    (fun k hk ↦ sub_eq_zero.mpr (hL_basis k hk))
    (Polynomial.natDegree_modByMonic_lt p hf hf1))

/-- **Bijection with orthogonal functionals**: for monic `f` of degree `d ≥ 1`,
`orthoMultiplicity f` equals the cardinality of `{L : DualF2 f // IsOrthoFunctional f L}`. -/
theorem orthoMultiplicity_eq_natCard_isOrthoFunctional {f : F2Poly}
    (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    orthoMultiplicity f = Nat.card {L : DualF2 f // IsOrthoFunctional f L} := by
  classical
  rw [orthoMultiplicity_eq_card_unitDegWords hf hd]
  let S := (unitDegWords f.natDegree).filter (fun w ↦ GenContFract.continuant w = f)
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective
    (fun w : {w // w ∈ S} ↦
      (⟨wordToFunctional hf hd (mem_unitDegWords_iff.mp (Finset.mem_filter.mp w.2).1).1
          (Finset.mem_filter.mp w.2).2,
        wordToFunctional_isOrthoFunctional hf hd
          (mem_unitDegWords_iff.mp (Finset.mem_filter.mp w.2).1).1
          (Finset.mem_filter.mp w.2).2⟩ : {L : DualF2 f // IsOrthoFunctional f L}))
    ⟨fun w1 w2 h ↦ Subtype.ext (wordToFunctional_injective hf hd
        (mem_unitDegWords_iff.mp (Finset.mem_filter.mp w1.2).1).1
        (mem_unitDegWords_iff.mp (Finset.mem_filter.mp w2.2).1).1
        (Finset.mem_filter.mp w1.2).2 (Finset.mem_filter.mp w2.2).2 (congrArg Subtype.val h)),
      fun ⟨L, hL⟩ ↦ ?_⟩)
  obtain ⟨w, hwS, hLw⟩ := orthoPolySeq_surjective hf hd hL
  exact ⟨⟨w, hwS⟩, Subtype.ext hLw⟩

end Papers.arxiv_2610_02352
