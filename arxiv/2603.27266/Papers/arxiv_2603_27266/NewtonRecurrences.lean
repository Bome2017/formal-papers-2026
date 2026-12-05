module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan Singh Mehta, "A note on the multiple
   zeta functions and their variants at identical arguments", arXiv:2603.27266,
   https://arxiv.org/abs/2603.27266, DOI: https://doi.org/10.1007/s44007-026-00253-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Papers.arxiv_2603_27266.Summability

import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary

/-!
# Symmetric Function Limits, Newton's Identities, and Fundamental Recurrences

This module formalizes the symmetric-polynomial approximations and fundamental Newton recurrences
from Section 1 of Pawan Singh Mehta, *A note on the multiple zeta functions and their variants at
identical arguments* (`arXiv:2603.27266`):
* Newton's identity for complete homogeneous symmetric polynomials (`natCast_mul_hsymm_eq_sum`);
* evaluation tuples `mzfTermSeq` and `mtfTermSeq` and their $N \to \infty$ limits to $\zeta_r(s)$,
  $\zeta_r^\star(s)$, $t_r(s)$, $t_r^\star(s)$, $\zeta(js)$, and $t(js)$ for $\Re(s) > 1$;
* the fundamental recursive formulas for all four functions at identical arguments.

## Main declarations

- `Papers.arxiv_2603_27266.natCast_mul_hsymm_eq_sum`: Newton's identity for `MvPolynomial.hsymm`.
- `Papers.arxiv_2603_27266.mzfTermSeq`, `Papers.arxiv_2603_27266.mzfTermSeq_def`,
  `Papers.arxiv_2603_27266.mtfTermSeq`, `Papers.arxiv_2603_27266.mtfTermSeq_def`: finite
  reciprocal-power evaluation tuples.
- `Papers.arxiv_2603_27266.tendsto_eval_esymm_mzfSeries`,
  `Papers.arxiv_2603_27266.tendsto_eval_hsymm_mzsfSeries`,
  `Papers.arxiv_2603_27266.tendsto_eval_esymm_mtfSeries`,
  `Papers.arxiv_2603_27266.tendsto_eval_hsymm_mtsfSeries`,
  `Papers.arxiv_2603_27266.tendsto_eval_psum_riemannZeta`,
  `Papers.arxiv_2603_27266.tendsto_eval_psum_mtfFun`: symmetric-polynomial limit formulas.
- `Papers.arxiv_2603_27266.natCast_mul_mzfSeries_const_eq_sum`,
  `Papers.arxiv_2603_27266.natCast_mul_mtfSeries_const_eq_sum`,
  `Papers.arxiv_2603_27266.natCast_mul_mzsfSeries_const_eq_sum`,
  `Papers.arxiv_2603_27266.natCast_mul_mtsfSeries_const_eq_sum`: fundamental recursive formulas.

## Source correspondence

Corresponds to `Overleaf_MZF_identical_agrgument.tex`
(Section 1, lines 130–166):
- Symmetric function limits (lines 130–147) and Newton's identities (lines 148–157):
  `natCast_mul_hsymm_eq_sum`, `tendsto_eval_*`.
- Equations `\label{fundamental-formula}` (line 160) and `\label{fundamental-formula-star}`
  (line 164): `natCast_mul_mzfSeries_const_eq_sum`, `natCast_mul_mtfSeries_const_eq_sum`,
  `natCast_mul_mzsfSeries_const_eq_sum`, `natCast_mul_mtsfSeries_const_eq_sum`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped Topology PowerSeries

namespace Papers.arxiv_2603_27266

section SymmetricAndNewton

/-- **Newton's identity for complete homogeneous symmetric polynomials**: over any commutative ring
$R$ and finite variable set $\sigma$,
$r\, h_r = \sum_{j=1}^r h_{r-j}\, p_j$. -/
theorem natCast_mul_hsymm_eq_sum {σ : Type*} [Fintype σ] {R : Type*} [CommRing R]
    [DecidableEq σ] (r : ℕ) :
    (r : MvPolynomial σ R) * MvPolynomial.hsymm σ R r =
      ∑ j ∈ Finset.Icc 1 r, MvPolynomial.hsymm σ R (r - j) * MvPolynomial.psum σ R j := by
  let H : PowerSeries (MvPolynomial σ R) := PowerSeries.mk (fun k ↦ MvPolynomial.hsymm σ R k)
  let E : PowerSeries (MvPolynomial σ R) :=
    PowerSeries.mk (fun k ↦ (-1 : MvPolynomial σ R) ^ k * MvPolynomial.esymm σ R k)
  let P : PowerSeries (MvPolynomial σ R) :=
    PowerSeries.mk (fun k ↦ if k = 0 then 0 else MvPolynomial.psum σ R k)
  have hHE : H * E = 1 := TauCeti.mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one R
  have hderiv_E : PowerSeries.X * d⁄dX E = -E * P := by
    refine PowerSeries.ext fun k ↦ ?_
    cases k with
    | zero => simp [E, P]
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      simp only [E, PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, P]
      have hnewt := MvPolynomial.mul_esymm_eq_sum σ R (k + 1)
      rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ] at hnewt
      simp only [lt_self_iff_false, ↓reduceIte, add_zero] at hnewt
      have hnewt' : ((k + 1 : ℕ) : MvPolynomial σ R) * MvPolynomial.esymm σ R (k + 1) =
          (-1 : MvPolynomial σ R) ^ (k + 1 + 1) *
            ∑ j ∈ Finset.range (k + 1), (-1 : MvPolynomial σ R) ^ j *
              MvPolynomial.esymm σ R j * MvPolynomial.psum σ R (k + 1 - j) := by
        rw [hnewt]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [Finset.mem_range.mp hj]
      have hsign : (-1 : MvPolynomial σ R) ^ (k + 1) * (-1 : MvPolynomial σ R) ^ (k + 1 + 1) =
          -1 := by
        rw [← pow_add, show k + 1 + (k + 1 + 1) = 2 * (k + 1) + 1 by omega, pow_succ, pow_mul]
        norm_num
      have hlhs : ((-1 : MvPolynomial σ R) ^ (k + 1) * MvPolynomial.esymm σ R (k + 1)) *
            ((k : MvPolynomial σ R) + 1) =
          -∑ j ∈ Finset.range (k + 1), (-1 : MvPolynomial σ R) ^ j * MvPolynomial.esymm σ R j *
            MvPolynomial.psum σ R (k + 1 - j) := by
        rw [← Nat.cast_add_one (R := MvPolynomial σ R) k, mul_assoc,
          mul_comm (MvPolynomial.esymm σ R (k + 1)), ← mul_assoc, mul_assoc, hnewt',
          ← mul_assoc, hsign, neg_one_mul]
      rw [Finset.sum_range_succ, hlhs]
      simp only [Nat.sub_self, ↓reduceIte, mul_zero, add_zero]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ne : k + 1 - j ≠ 0 := by
        have := Finset.mem_range.mp hj
        omega
      simp only [hj_ne, ↓reduceIte]
      ring
  have hderiv_HE : d⁄dX H * E + H * d⁄dX E = 0 := by
    have hleib := PowerSeries.derivative.leibniz H E
    simp only [hHE, PowerSeries.derivative_one, smul_eq_mul] at hleib
    rw [add_comm, mul_comm E] at hleib
    exact hleib.symm
  have hXE : PowerSeries.X * d⁄dX H = H * P := by
    have hmul := congrArg (fun z ↦ PowerSeries.X * H * z) hderiv_HE
    have hsimp : PowerSeries.X * H * (d⁄dX H * E + H * d⁄dX E) =
          (PowerSeries.X * d⁄dX H) * (H * E) + H * H * (PowerSeries.X * d⁄dX E) := by ring
    rw [hsimp, hHE, mul_one, hderiv_E, mul_zero] at hmul
    have hcalc : H * H * (-E * P) = -(H * E) * (H * P) := by ring
    rw [hcalc, hHE, neg_mul, one_mul, ← sub_eq_add_neg] at hmul
    exact eq_of_sub_eq_zero hmul
  have hcoeff := congrArg (PowerSeries.coeff r) hXE
  cases r with
  | zero => simp
  | succ r =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
    simp only [H, P, PowerSeries.coeff_mk] at hcoeff
    rw [Nat.cast_add_one, mul_comm, hcoeff, Finset.sum_range_succ]
    simp only [Nat.sub_self, ↓reduceIte, mul_zero, add_zero]
    refine Finset.sum_nbij' (fun x ↦ r + 1 - x) (fun j ↦ r + 1 - j) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hx' : x < r + 1 := Finset.mem_range.mp hx
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨_, _⟩
      exact Finset.mem_range.mpr (by omega)
    · intro x hx
      have hx' : x < r + 1 := Finset.mem_range.mp hx
      omega
    · intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨_, _⟩
      omega
    · intro x hx
      have hx' : x < r + 1 := Finset.mem_range.mp hx
      have hne : r + 1 - x ≠ 0 := by omega
      simp only [hne, ↓reduceIte, Nat.sub_sub_self hx'.le]

/-- Evaluation family $(1^{-s}, 2^{-s}, \dots, N^{-s}) : \mathrm{Fin}\,N \to \mathbb{C}$ for
approximating $\zeta_r(s)$ and $\zeta_r^\star(s)$ by symmetric polynomials. -/
noncomputable def mzfTermSeq (s : ℂ) (N : ℕ) : Fin N → ℂ :=
  fun k ↦ ((k.1 + 1 : ℂ) ^ s)⁻¹

/-- Definitional formula for `mzfTermSeq`. -/
theorem mzfTermSeq_def (s : ℂ) (N : ℕ) (k : Fin N) :
    mzfTermSeq s N k = ((k.1 + 1 : ℂ) ^ s)⁻¹ :=
  rfl

/-- Evaluation family $(1^{-s}, 3^{-s}, \dots, (2N-1)^{-s}) : \mathrm{Fin}\,N \to \mathbb{C}$ for
approximating $t_r(s)$ and $t_r^\star(s)$ by symmetric polynomials. -/
noncomputable def mtfTermSeq (s : ℂ) (N : ℕ) : Fin N → ℂ :=
  fun k ↦ (((2 * k.1 + 1 : ℕ) : ℂ) ^ s)⁻¹

/-- Definitional formula for `mtfTermSeq`. -/
theorem mtfTermSeq_def (s : ℂ) (N : ℕ) (k : Fin N) :
    mtfTermSeq s N k = (((2 * k.1 + 1 : ℕ) : ℂ) ^ s)⁻¹ :=
  rfl

private lemma strictAntiFinEquiv_left {N r : ℕ} (n₁ n₂ : {n : Fin r → Fin N // StrictAnti n})
    (h : Finset.univ.image n₁.1 = Finset.univ.image n₂.1) : n₁ = n₂ := by
  apply Subtype.ext
  funext i
  let t : Finset (Fin N) := Finset.univ.image n₁.1
  have hc : t.card = r := by
    rw [Finset.card_image_of_injective _ n₁.2.injective, Finset.card_univ, Fintype.card_fin]
  let f₁ : Fin r → Fin N := fun j ↦ n₁.1 (Fin.rev j)
  let f₂ : Fin r → Fin N := fun j ↦ n₂.1 (Fin.rev j)
  have hf₁_mono : StrictMono f₁ := fun a b hab ↦ n₁.2 (Fin.rev_lt_rev.mpr hab)
  have hf₂_mono : StrictMono f₂ := fun a b hab ↦ n₂.2 (Fin.rev_lt_rev.mpr hab)
  have hf₁_mem : ∀ j, f₁ j ∈ t := fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hf₂_mem : ∀ j, f₂ j ∈ t := fun j ↦ by
    dsimp only [t]
    rw [h]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hu₁ := Finset.orderEmbOfFin_unique hc hf₁_mem hf₁_mono
  have hu₂ := Finset.orderEmbOfFin_unique hc hf₂_mem hf₂_mono
  have hrev := congrFun (hu₁.trans hu₂.symm) (Fin.rev i)
  simpa only [f₁, f₂, Fin.rev_rev] using hrev

private def strictAntiFinEquivPowersetCard (N r : ℕ) :
    {n : Fin r → Fin N // StrictAnti n} ≃ {t : Finset (Fin N) // t.card = r} where
  toFun n := ⟨Finset.univ.image n.1, by
    rw [Finset.card_image_of_injective _ n.2.injective, Finset.card_univ, Fintype.card_fin]⟩
  invFun t :=
    ⟨fun i ↦ t.1.orderEmbOfFin t.2 (Fin.rev i),
      fun _ _ hij ↦ (t.1.orderEmbOfFin t.2).strictMono (Fin.rev_lt_rev.mpr hij)⟩
  left_inv n := strictAntiFinEquiv_left _ _ (by
    let s : Finset (Fin N) := Finset.univ.image n.1
    have hc : s.card = r := by
      rw [Finset.card_image_of_injective _ n.2.injective, Finset.card_univ, Fintype.card_fin]
    change Finset.univ.image (fun i : Fin r ↦ s.orderEmbOfFin hc (Fin.rev i)) = s
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem _ _ _
    · intro hx
      have hmem : x ∈ Set.range (s.orderEmbOfFin hc) := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      rcases hmem with ⟨j, rfl⟩
      exact ⟨Fin.rev j, by simp⟩)
  right_inv t := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem _ _ _
    · intro hx
      have hmem : x ∈ Set.range (t.1.orderEmbOfFin t.2) := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      rcases hmem with ⟨j, rfl⟩
      exact ⟨Fin.rev j, by simp⟩

private lemma sortedGE_getElem_antitone {N r : ℕ} (s : Sym (Fin N) r) :
    Antitone (fun i : Fin r ↦
      (s.1.sort (· ≥ ·))[i.1]'(by rw [Multiset.length_sort, s.2]; exact i.isLt)) := by
  have hsorted : (s.1.sort (· ≥ ·)).SortedGE := (Multiset.pairwise_sort s.1 (· ≥ ·)).sortedGE
  intro i j hij
  exact hsorted.antitone_get hij

private def antitoneFinEquivSym (N r : ℕ) :
    {n : Fin r → Fin N // Antitone n} ≃ Sym (Fin N) r where
  toFun n := ⟨(List.ofFn n.1 : Multiset (Fin N)), by simp⟩
  invFun s :=
    ⟨fun i ↦ (s.1.sort (· ≥ ·))[i.1]'(by rw [Multiset.length_sort, s.2]; exact i.isLt),
      sortedGE_getElem_antitone s⟩
  left_inv n := by
    apply Subtype.ext
    have hsorted₁ : (List.ofFn n.1).SortedGE := n.2.sortedGE_ofFn
    have hperm : List.Perm ((↑(List.ofFn n.1) : Multiset (Fin N)).sort (· ≥ ·))
        (List.ofFn n.1) := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    have hsorted₂ : ((↑(List.ofFn n.1) : Multiset (Fin N)).sort (· ≥ ·)).SortedGE :=
      (Multiset.pairwise_sort _ (· ≥ ·)).sortedGE
    have hlist_eq := hperm.eq_of_sortedGE hsorted₂ hsorted₁
    funext i
    have hopt := congrArg (fun l : List (Fin N) ↦ l[i.1]?) hlist_eq
    have hlen : ((↑(List.ofFn n.1) : Multiset (Fin N)).sort (· ≥ ·)).length = r := by
      rw [Multiset.length_sort, Multiset.coe_card, List.length_ofFn]
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact i.isLt),
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt)] at hopt
    simpa using Option.some.inj hopt
  right_inv s := by
    apply Subtype.ext
    have hlen : (s.1.sort (· ≥ ·)).length = r := by rw [Multiset.length_sort, s.2]
    have hlist : List.ofFn
        (fun i : Fin r ↦ (s.1.sort (· ≥ ·))[i.1]'(by rw [hlen]; exact i.isLt)) =
        s.1.sort (· ≥ ·) := by
      refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
      simp
    change Multiset.ofList (List.ofFn _) = s.1
    rw [hlist, Multiset.sort_eq]

private def finPredEmb {r : ℕ} (P : (Fin r → ℕ) → Prop) (N : ℕ) :
    {n : Fin r → Fin N // P (fun i ↦ n i)} ↪ {n : Fin r → ℕ // P n} where
  toFun u := ⟨fun i ↦ u.1 i, u.2⟩
  inj' _ _ h := Subtype.ext (funext fun i ↦ Fin.ext (congrFun (Subtype.mk.inj h) i))

private lemma tendsto_finset_map_finPredEmb {r : ℕ} (P : (Fin r → ℕ) → Prop)
    [∀ N, DecidablePred fun n : Fin r → Fin N ↦ P (fun i ↦ (n i : ℕ))] :
    Tendsto (fun N : ℕ ↦ Finset.univ.map (finPredEmb P N)) atTop atTop := by
  rw [tendsto_atTop]
  intro F
  refine eventually_atTop.mpr
    ⟨F.sup (fun v ↦ Finset.univ.sup (fun i ↦ v.1 i + 1)), fun N hN v hv ↦ ?_⟩
  have hlt : ∀ i : Fin r, v.1 i < N := fun i ↦ by
    have h1 : v.1 i + 1 ≤ Finset.univ.sup (fun j ↦ v.1 j + 1) :=
      Finset.le_sup (f := fun j ↦ v.1 j + 1) (Finset.mem_univ i)
    have h2 : Finset.univ.sup (fun j ↦ v.1 j + 1) ≤
        F.sup (fun w ↦ Finset.univ.sup (fun j ↦ w.1 j + 1)) :=
      Finset.le_sup (f := fun w ↦ Finset.univ.sup (fun j ↦ w.1 j + 1)) hv
    omega
  exact Finset.mem_map.mpr ⟨⟨fun i ↦ ⟨v.1 i, hlt i⟩, v.2⟩, Finset.mem_univ _, rfl⟩

private def strictAntiFinNatCastEquiv (N r : ℕ) :
    {n : Fin r → Fin N // StrictAnti (fun i ↦ (n i : ℕ))} ≃
      {n : Fin r → Fin N // StrictAnti n} where
  toFun u := ⟨u.1, fun _ _ hij ↦ Fin.mk_lt_mk.mp (u.2 hij)⟩
  invFun u := ⟨u.1, fun _ _ hij ↦ u.2 hij⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def antitoneFinNatCastEquiv (N r : ℕ) :
    {n : Fin r → Fin N // Antitone (fun i ↦ (n i : ℕ))} ≃
      {n : Fin r → Fin N // Antitone n} where
  toFun u := ⟨u.1, fun _ _ hij ↦ Fin.mk_le_mk.mp (u.2 hij)⟩
  invFun u := ⟨u.1, show Antitone (fun i ↦ (u.1 i : ℕ)) from fun _ _ hij ↦ u.2 hij⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma tendsto_eval_esymm_of_summable (r : ℕ) (g : ℕ → ℂ)
    (hsum : Summable (fun n : {n : Fin r → ℕ // StrictAnti n} ↦ ∏ i : Fin r, g (n.1 i))) :
    Tendsto (fun N : ℕ ↦ MvPolynomial.eval (fun k : Fin N ↦ g k.1)
        (MvPolynomial.esymm (Fin N) ℂ r))
      atTop (𝓝 (∑' n : {n : Fin r → ℕ // StrictAnti n}, ∏ i : Fin r, g (n.1 i))) := by
  refine (hsum.hasSum.comp (tendsto_finset_map_finPredEmb StrictAnti)).congr fun N ↦ ?_
  dsimp only [Function.comp_def]
  rw [Finset.sum_map, ← (strictAntiFinNatCastEquiv N r).symm.sum_comp,
    MvPolynomial.esymm_eq_sum_subtype, map_sum, ← (strictAntiFinEquivPowersetCard N r).sum_comp]
  refine Fintype.sum_congr _ _ fun u ↦ ?_
  dsimp only [strictAntiFinEquivPowersetCard, strictAntiFinNatCastEquiv,
    Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
  rw [map_prod, Finset.prod_image (fun a _ b _ h ↦ u.2.injective h)]
  simp only [MvPolynomial.eval_X]
  rfl

private lemma antitoneFinEquivSym_coe (N r : ℕ) (u : {n : Fin r → Fin N // Antitone n}) :
    (antitoneFinEquivSym N r u).1 = (List.ofFn u.1 : Multiset (Fin N)) :=
  rfl

private lemma tendsto_eval_hsymm_of_summable (r : ℕ) (g : ℕ → ℂ)
    (hsum : Summable (fun n : {n : Fin r → ℕ // Antitone n} ↦ ∏ i : Fin r, g (n.1 i))) :
    Tendsto (fun N : ℕ ↦ MvPolynomial.eval (fun k : Fin N ↦ g k.1)
        (MvPolynomial.hsymm (Fin N) ℂ r))
      atTop (𝓝 (∑' n : {n : Fin r → ℕ // Antitone n}, ∏ i : Fin r, g (n.1 i))) := by
  refine (hsum.hasSum.comp (tendsto_finset_map_finPredEmb Antitone)).congr fun N ↦ ?_
  dsimp only [Function.comp_def]
  rw [Finset.sum_map, ← (antitoneFinNatCastEquiv N r).symm.sum_comp,
    TauCeti.eval_hsymm, ← (antitoneFinEquivSym N r).sum_comp]
  refine Fintype.sum_congr _ _ fun u ↦ ?_
  change (∏ i : Fin r, g (u.1 i).1) =
    (Multiset.map (fun k : Fin N ↦ g k.1) (antitoneFinEquivSym N r u).1).prod
  rw [antitoneFinEquivSym_coe, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
  rfl

private lemma tendsto_eval_psum_of_hasSum (j : ℕ) (g : ℕ → ℂ) {L : ℂ}
    (hsum : HasSum (fun k : ℕ ↦ g k ^ j) L) :
    Tendsto (fun N : ℕ ↦ MvPolynomial.eval (fun k : Fin N ↦ g k.1)
        (MvPolynomial.psum (Fin N) ℂ j))
      atTop (𝓝 L) := by
  refine hsum.tendsto_sum_nat.congr fun N ↦ ?_
  simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.eval_X]
  exact (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ g k ^ j) N).symm

/-- Limit formula for $\zeta_r(s)$ via elementary symmetric polynomials: for $\Re(s) > 1$,
$\lim_{N \to \infty} e_r(1^{-s}, 2^{-s}, \dots, N^{-s}) = \zeta_r(s)$. -/
theorem tendsto_eval_esymm_mzfSeries (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ ↦ MvPolynomial.eval (mzfTermSeq s N) (MvPolynomial.esymm (Fin N) ℂ r))
      atTop (𝓝 (mzfSeries fun _ : Fin r ↦ s)) := by
  have hmem : (fun _ : Fin r ↦ s) ∈ mzfDomain r := mem_mzfDomain_of_one_lt_re fun _ ↦ hs
  rw [mzfSeries_def]
  exact (tendsto_eval_esymm_of_summable r (fun k : ℕ ↦ ((k + 1 : ℂ) ^ s)⁻¹)
    (summable_mzfSeries_of_mem hmem)).congr fun _ ↦ rfl

/-- Limit formula for $\zeta_r^\star(s)$ via complete homogeneous symmetric polynomials: for
$\Re(s) > 1$, $\lim_{N \to \infty} h_r(1^{-s}, 2^{-s}, \dots, N^{-s}) = \zeta_r^\star(s)$. -/
theorem tendsto_eval_hsymm_mzsfSeries (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ ↦ MvPolynomial.eval (mzfTermSeq s N) (MvPolynomial.hsymm (Fin N) ℂ r))
      atTop (𝓝 (mzsfSeries fun _ : Fin r ↦ s)) := by
  have hmem : (fun _ : Fin r ↦ s) ∈ mzfDomain r := mem_mzfDomain_of_one_lt_re fun _ ↦ hs
  rw [mzsfSeries_def]
  exact (tendsto_eval_hsymm_of_summable r (fun k : ℕ ↦ ((k + 1 : ℂ) ^ s)⁻¹)
    (summable_mzsfSeries_of_mem hmem)).congr fun _ ↦ rfl

/-- Limit formula for $t_r(s)$ via elementary symmetric polynomials: for $\Re(s) > 1$,
$\lim_{N \to \infty} e_r(1^{-s}, 3^{-s}, \dots, (2N-1)^{-s}) = t_r(s)$. -/
theorem tendsto_eval_esymm_mtfSeries (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ ↦ MvPolynomial.eval (mtfTermSeq s N) (MvPolynomial.esymm (Fin N) ℂ r))
      atTop (𝓝 (mtfSeries fun _ : Fin r ↦ s)) := by
  have hmem : (fun _ : Fin r ↦ s) ∈ mzfDomain r := mem_mzfDomain_of_one_lt_re fun _ ↦ hs
  rw [mtfSeries_def]
  exact (tendsto_eval_esymm_of_summable r (fun k : ℕ ↦ (((2 * k + 1 : ℕ) : ℂ) ^ s)⁻¹)
    (summable_mtfSeries_of_mem hmem)).congr fun _ ↦ rfl

/-- Limit formula for $t_r^\star(s)$ via complete homogeneous symmetric polynomials: for
$\Re(s) > 1$, $\lim_{N \to \infty} h_r(1^{-s}, 3^{-s}, \dots, (2N-1)^{-s}) = t_r^\star(s)$. -/
theorem tendsto_eval_hsymm_mtsfSeries (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ ↦ MvPolynomial.eval (mtfTermSeq s N) (MvPolynomial.hsymm (Fin N) ℂ r))
      atTop (𝓝 (mtsfSeries fun _ : Fin r ↦ s)) := by
  have hmem : (fun _ : Fin r ↦ s) ∈ mzfDomain r := mem_mzfDomain_of_one_lt_re fun _ ↦ hs
  rw [mtsfSeries_def]
  exact (tendsto_eval_hsymm_of_summable r (fun k : ℕ ↦ (((2 * k + 1 : ℕ) : ℂ) ^ s)⁻¹)
    (summable_mtsfSeries_of_mem hmem)).congr fun _ ↦ rfl

private lemma cpow_inv_pow (a : ℂ) (j : ℕ) (s : ℂ) :
    ((a ^ s)⁻¹) ^ j = (a ^ ((j : ℂ) * s))⁻¹ := by
  rw [inv_pow, ← Complex.cpow_nat_mul]

/-- Power-sum limit formula for $\zeta(js)$: for integers $j \ge 1$ and $s \in \mathbb{C}$ with
$\Re(s) > 1$, $\lim_{N \to \infty} p_j(1^{-s}, 2^{-s}, \dots, N^{-s}) = \zeta(j s)$. -/
theorem tendsto_eval_psum_riemannZeta {j : ℕ} (hj : 1 ≤ j) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ ↦ MvPolynomial.eval (mzfTermSeq s N) (MvPolynomial.psum (Fin N) ℂ j))
      atTop (𝓝 (riemannZeta ((j : ℂ) * s))) := by
  have hjs : 1 < ((j : ℂ) * s).re := by
    have hj_pos : (1 : ℝ) ≤ j := by exact_mod_cast hj
    simpa only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] using
      lt_of_lt_of_le hs (le_mul_of_one_le_left (by linarith) hj_pos)
  have hz : riemannZeta ((j : ℂ) * s) = ∑' k : ℕ, ((k + 1 : ℂ) ^ ((j : ℂ) * s))⁻¹ := by
    simpa only [one_div] using zeta_eq_tsum_one_div_nat_add_one_cpow hjs
  have hsum : HasSum (fun k : ℕ ↦ (((k + 1 : ℂ) ^ s)⁻¹) ^ j) (riemannZeta ((j : ℂ) * s)) := by
    rw [hz]
    refine (summable_norm_riemannZeta_terms hjs).of_norm.hasSum.congr_fun fun k ↦ ?_
    exact cpow_inv_pow (k + 1 : ℂ) j s
  exact (tendsto_eval_psum_of_hasSum j (fun k : ℕ ↦ ((k + 1 : ℂ) ^ s)⁻¹) hsum).congr fun _ ↦ rfl

/-- Power-sum limit formula for $t(js)$: for integers $j \ge 1$ and $s \in \mathbb{C}$ with
$\Re(s) > 1$, $\lim_{N \to \infty} p_j(1^{-s}, 3^{-s}, \dots, (2N-1)^{-s}) = t(j s)$. -/
theorem tendsto_eval_psum_mtfFun {j : ℕ} (hj : 1 ≤ j) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ ↦ MvPolynomial.eval (mtfTermSeq s N) (MvPolynomial.psum (Fin N) ℂ j))
      atTop (𝓝 (mtfFun ((j : ℂ) * s))) := by
  have hjs : 1 < ((j : ℂ) * s).re := by
    have hj_pos : (1 : ℝ) ≤ j := by exact_mod_cast hj
    simpa only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] using
      lt_of_lt_of_le hs (le_mul_of_one_le_left (by linarith) hj_pos)
  have hsum : HasSum (fun k : ℕ ↦ ((((2 * k + 1 : ℕ) : ℂ) ^ s)⁻¹) ^ j)
      (mtfFun ((j : ℂ) * s)) := by
    refine (hasSum_mtfFun_of_one_lt_re hjs).congr_fun fun k ↦ ?_
    exact cpow_inv_pow ((2 * k + 1 : ℕ) : ℂ) j s
  exact (tendsto_eval_psum_of_hasSum j (fun k : ℕ ↦ (((2 * k + 1 : ℕ) : ℂ) ^ s)⁻¹)
    hsum).congr fun _ ↦ rfl

private lemma newton_esymm_limit {r : ℕ} (x : ∀ N : ℕ, Fin N → ℂ)
    {e : ℕ → ℂ} {p : ℕ → ℂ}
    (he : ∀ k, Tendsto (fun N : ℕ ↦ MvPolynomial.eval (x N) (MvPolynomial.esymm (Fin N) ℂ k))
      atTop (𝓝 (e k)))
    (hp : ∀ j, 1 ≤ j → j ≤ r →
      Tendsto (fun N : ℕ ↦ MvPolynomial.eval (x N) (MvPolynomial.psum (Fin N) ℂ j))
        atTop (𝓝 (p j))) :
    (r : ℂ) * e r = ∑ j ∈ Finset.Icc 1 r, (-1 : ℂ) ^ (j - 1) * e (r - j) * p j := by
  have h1 : Tendsto (fun N : ℕ ↦ (r : ℂ) * MvPolynomial.eval (x N)
      (MvPolynomial.esymm (Fin N) ℂ r)) atTop (𝓝 ((r : ℂ) * e r)) :=
    tendsto_const_nhds.mul (he r)
  have h2 : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc 1 r,
      (-1 : ℂ) ^ (j - 1) *
        MvPolynomial.eval (x N) (MvPolynomial.esymm (Fin N) ℂ (r - j)) *
        MvPolynomial.eval (x N) (MvPolynomial.psum (Fin N) ℂ j))
      atTop (𝓝 (∑ j ∈ Finset.Icc 1 r, (-1 : ℂ) ^ (j - 1) * e (r - j) * p j)) := by
    refine tendsto_finsetSum _ fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjr⟩
    exact (tendsto_const_nhds.mul (he (r - j))).mul (hp j hj1 hjr)
  refine tendsto_nhds_unique h1 (h2.congr fun N ↦ ?_)
  have hnewt := congrArg (MvPolynomial.eval (x N)) (MvPolynomial.mul_esymm_eq_sum (Fin N) ℂ r)
  rw [map_mul, map_natCast, map_mul, map_pow, map_neg, map_one, map_sum,
    Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hnewt
  rw [hnewt, Finset.mul_sum]
  have hfilt : {a ∈ Finset.range (r + 1) | a < r} = Finset.range r := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hmap : ∑ a ∈ Finset.range r, (-1 : ℂ) ^ (r + 1) *
      ((-1 : ℂ) ^ a * MvPolynomial.eval (x N) (MvPolynomial.esymm (Fin N) ℂ a) *
        MvPolynomial.eval (x N) (MvPolynomial.psum (Fin N) ℂ (r - a))) =
      ∑ j ∈ Finset.Icc 1 r, (-1 : ℂ) ^ (j - 1) *
        MvPolynomial.eval (x N) (MvPolynomial.esymm (Fin N) ℂ (r - j)) *
        MvPolynomial.eval (x N) (MvPolynomial.psum (Fin N) ℂ j) := by
    refine Finset.sum_nbij' (fun a ↦ r - a) (fun j ↦ r - j) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      have ha' : a < r := Finset.mem_range.mp ha
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨_, _⟩
      exact Finset.mem_range.mpr (by omega)
    · intro a ha
      have ha' : a < r := Finset.mem_range.mp ha
      omega
    · intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨_, _⟩
      omega
    · intro a ha
      have ha' : a < r := Finset.mem_range.mp ha
      have hpow : (-1 : ℂ) ^ (r + 1) * (-1 : ℂ) ^ a = (-1 : ℂ) ^ (r - a - 1) := by
        rw [← pow_add, show r + 1 + a = (r - a - 1) + 2 * (a + 1) by omega, pow_add, pow_mul]
        norm_num
      rw [Nat.sub_sub_self ha'.le]
      calc
        (-1 : ℂ) ^ (r + 1) *
            ((-1 : ℂ) ^ a * MvPolynomial.eval (x N) (MvPolynomial.esymm (Fin N) ℂ a) *
              MvPolynomial.eval (x N) (MvPolynomial.psum (Fin N) ℂ (r - a)))
            = ((-1 : ℂ) ^ (r + 1) * (-1 : ℂ) ^ a) *
                MvPolynomial.eval (x N) (MvPolynomial.esymm (Fin N) ℂ a) *
                MvPolynomial.eval (x N) (MvPolynomial.psum (Fin N) ℂ (r - a)) := by ring
        _ = (-1 : ℂ) ^ (r - a - 1) *
              MvPolynomial.eval (x N) (MvPolynomial.esymm (Fin N) ℂ a) *
              MvPolynomial.eval (x N) (MvPolynomial.psum (Fin N) ℂ (r - a)) := by rw [hpow]
  have hsum_filt :
      ∑ a ∈ Finset.range (r + 1),
        (-1 : ℂ) ^ (r + 1) *
          (if a < r then
            (-1 : ℂ) ^ a * MvPolynomial.eval (x N) (MvPolynomial.esymm (Fin N) ℂ a) *
              MvPolynomial.eval (x N) (MvPolynomial.psum (Fin N) ℂ (r - a))
          else 0) =
      ∑ j ∈ Finset.Icc 1 r,
        (-1 : ℂ) ^ (j - 1) *
          MvPolynomial.eval (x N) (MvPolynomial.esymm (Fin N) ℂ (r - j)) *
          MvPolynomial.eval (x N) (MvPolynomial.psum (Fin N) ℂ j) := by
    simp_rw [mul_ite, mul_zero, ← Finset.sum_filter, hfilt]
    exact hmap
  rw [← hsum_filt]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a < r
  · simp [ha, map_mul, map_pow, map_neg, map_one]
  · simp [ha]

private lemma newton_hsymm_limit {r : ℕ} (x : ∀ N : ℕ, Fin N → ℂ)
    {h : ℕ → ℂ} {p : ℕ → ℂ}
    (hh : ∀ k, Tendsto (fun N : ℕ ↦ MvPolynomial.eval (x N) (MvPolynomial.hsymm (Fin N) ℂ k))
      atTop (𝓝 (h k)))
    (hp : ∀ j, 1 ≤ j → j ≤ r →
      Tendsto (fun N : ℕ ↦ MvPolynomial.eval (x N) (MvPolynomial.psum (Fin N) ℂ j))
        atTop (𝓝 (p j))) :
    (r : ℂ) * h r = ∑ j ∈ Finset.Icc 1 r, h (r - j) * p j := by
  have h1 : Tendsto (fun N : ℕ ↦ (r : ℂ) * MvPolynomial.eval (x N)
      (MvPolynomial.hsymm (Fin N) ℂ r)) atTop (𝓝 ((r : ℂ) * h r)) :=
    tendsto_const_nhds.mul (hh r)
  have h2 : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc 1 r,
      MvPolynomial.eval (x N) (MvPolynomial.hsymm (Fin N) ℂ (r - j)) *
        MvPolynomial.eval (x N) (MvPolynomial.psum (Fin N) ℂ j))
      atTop (𝓝 (∑ j ∈ Finset.Icc 1 r, h (r - j) * p j)) := by
    refine tendsto_finsetSum _ fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjr⟩
    exact (hh (r - j)).mul (hp j hj1 hjr)
  refine tendsto_nhds_unique h1 (h2.congr fun N ↦ ?_)
  have hnewt := congrArg (MvPolynomial.eval (x N))
    (natCast_mul_hsymm_eq_sum (σ := Fin N) (R := ℂ) r)
  simpa only [map_mul, map_natCast, map_sum] using hnewt.symm

/-- **Fundamental recursive formula for multiple zeta functions**:
for $r \ge 1$ and $\Re(s) > 1$,
$r\,\zeta_r(s) = \sum_{j=1}^r (-1)^{j-1}\,\zeta_{r-j}(s)\,\zeta(js)$. -/
theorem natCast_mul_mzfSeries_const_eq_sum (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    (r : ℂ) * mzfSeries (fun _ : Fin r ↦ s) =
      ∑ j ∈ Finset.Icc 1 r,
        (-1 : ℂ) ^ (j - 1) * mzfSeries (fun _ : Fin (r - j) ↦ s) *
          riemannZeta ((j : ℂ) * s) :=
  newton_esymm_limit (mzfTermSeq s) (fun k ↦ tendsto_eval_esymm_mzfSeries k hs)
    (fun _ hj _ ↦ tendsto_eval_psum_riemannZeta hj hs)

/-- **Fundamental recursive formula for multiple $t$-functions**:
for $r \ge 1$ and $\Re(s) > 1$,
$r\,t_r(s) = \sum_{j=1}^r (-1)^{j-1}\,t_{r-j}(s)\,t(js)$. -/
theorem natCast_mul_mtfSeries_const_eq_sum (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    (r : ℂ) * mtfSeries (fun _ : Fin r ↦ s) =
      ∑ j ∈ Finset.Icc 1 r,
        (-1 : ℂ) ^ (j - 1) * mtfSeries (fun _ : Fin (r - j) ↦ s) * mtfFun ((j : ℂ) * s) :=
  newton_esymm_limit (mtfTermSeq s) (fun k ↦ tendsto_eval_esymm_mtfSeries k hs)
    (fun _ hj _ ↦ tendsto_eval_psum_mtfFun hj hs)

/-- **Fundamental recursive formula for multiple zeta-star functions**: for $r \ge 1$ and
$\Re(s) > 1$,
$r\,\zeta_r^\star(s) = \sum_{j=1}^r \zeta_{r-j}^\star(s)\,\zeta(js)$. -/
theorem natCast_mul_mzsfSeries_const_eq_sum (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    (r : ℂ) * mzsfSeries (fun _ : Fin r ↦ s) =
      ∑ j ∈ Finset.Icc 1 r,
        mzsfSeries (fun _ : Fin (r - j) ↦ s) * riemannZeta ((j : ℂ) * s) :=
  newton_hsymm_limit (mzfTermSeq s) (fun k ↦ tendsto_eval_hsymm_mzsfSeries k hs)
    (fun _ hj _ ↦ tendsto_eval_psum_riemannZeta hj hs)

/-- **Fundamental recursive formula for multiple $t$-star functions**: for $r \ge 1$ and $\Re(s)
> 1$,
$r\,t_r^\star(s) = \sum_{j=1}^r t_{r-j}^\star(s)\,t(js)$. -/
theorem natCast_mul_mtsfSeries_const_eq_sum (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    (r : ℂ) * mtsfSeries (fun _ : Fin r ↦ s) =
      ∑ j ∈ Finset.Icc 1 r,
        mtsfSeries (fun _ : Fin (r - j) ↦ s) * mtfFun ((j : ℂ) * s) :=
  newton_hsymm_limit (mtfTermSeq s) (fun k ↦ tendsto_eval_hsymm_mtsfSeries k hs)
    (fun _ hj _ ↦ tendsto_eval_psum_mtfFun hj hs)

end SymmetricAndNewton

end Papers.arxiv_2603_27266
