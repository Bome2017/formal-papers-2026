module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alejandro Villegas Acuña,
   "Bourgain-Morrey sequence spaces: structural properties, relations to classical $\ell^{p}$
   spaces and duality", arXiv:2602.00322, https://arxiv.org/abs/2602.00322. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Papers.arxiv_2602_00322.BlockSpaceOps

import Mathlib.Analysis.Normed.Lp.lpHolder
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule

/-!
# Preduality, Reflexivity, and Duality for Discrete Bourgain–Morrey Sequence Spaces

This module formalizes the preduality $\ell^p_{q, r}(\mathbb{Z}) \simeq_{\mathrm{li}}
(\mathrm{h}^{p'}_{q', r'}(\mathbb{Z}))^*$, reflexivity of $\ell^p_{q, r}(\mathbb{Z})$ and
$\mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$, and the full duality identification
$(\ell^p_{q, r}(\mathbb{Z}))^* \simeq_{\mathrm{li}} \mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_00322.summable_pairing` and `Papers.arxiv_2602_00322.predualCLM`:
  canonical pairing between $\ell^p_{q, r}(\mathbb{Z})$ and $\mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$.
* `Papers.arxiv_2602_00322.predualEquiv`: Theorem 6.4, linear isometric isomorphism
  $\ell^p_{q, r}(\mathbb{Z}) \simeq_{\mathrm{li}} (\mathrm{h}^{p'}_{q', r'}(\mathbb{Z}))^*$.
* `Papers.arxiv_2602_00322.BourgainMorreySeq.surjective_inclusionInDoubleDual` and
  `Papers.arxiv_2602_00322.BlockSpace.surjective_inclusionInDoubleDual`: Proposition 6.6,
  reflexivity in the interior range.
* `Papers.arxiv_2602_00322.dualEquivBlockSpace` and `Papers.arxiv_2602_00322.duality_main`:
  Theorem 6.7 and Theorem 2.4.

## Source correspondence

* Section 2 (Theorem 2.4): `duality_main`.
* Section 6.2:
  - Preduality (Theorem 6.4): `predualEquiv`.
  - Reflexivity (Proposition 6.6): `BourgainMorreySeq.surjective_inclusionInDoubleDual`,
    `BlockSpace.surjective_inclusionInDoubleDual`.
  - Duality (Theorem 6.7): `dualEquivBlockSpace`, `dualEquivBlockSpace_apply`,
    `dualEquivBlockSpace_symm_apply`.
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2602_00322

/-! ### Section 6: Preduality, reflexivity, and duality -/

section Preduality

variable {p q r p' q' r' : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ r)] [Fact (1 ≤ p')] [Fact (1 ≤ q')] [Fact (1 ≤ r')]
  [p.HolderConjugate p'] [q.HolderConjugate q'] [r.HolderConjugate r']

/-- For $x \in \ell^p_{q, r}(\mathbb{Z})$ and $y \in \mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$ with
admissible block decomposition $y = \sum \lambda_{j, k} a_{j, k}$, the coordinatewise series
$m \mapsto x(m) y(m)$ is summable and satisfies
$\sum_m |x(m) y(m)| \le \|x\|_{\ell^p_{q, r}} \|\lambda\|_{\ell^{r'}}$. -/
private theorem summable_mul_of_isBlockDecomposition (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞)
    (x : BourgainMorreySeq p q r) {y : ℤ → ℝ} {lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r'}
    {a : ℕ × ℤ → ℤ → ℝ} (hdec : IsBlockDecomposition p' q' r' y lam a) :
    Summable (fun m : ℤ ↦ x m * y m) ∧
      (∑' m : ℤ, |x m * y m|) ≤ ‖x‖ * ‖lam‖ := by
  have _ : Fact (q' < p') := ⟨holderConjugate_lt hp₁ hpq hq⟩
  have hr' : r' ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r')).ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hp' : p' ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p')).ne'
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_top : p ≠ ∞ := (hpq.trans hq.lt_top).ne
  let lamAbs : lp (fun _ : ℕ × ℤ ↦ ℝ) r' :=
    ⟨fun jk ↦ |lam jk|, (lp.memℓp lam).mono' fun jk ↦ by simp [Real.norm_eq_abs]⟩
  have hlamAbs_norm : ‖lamAbs‖ = ‖lam‖ := by
    have hle₁ : ‖lamAbs‖ ≤ ‖lam‖ := lp.norm_mono hr' fun jk ↦ by simp [lamAbs, Real.norm_eq_abs]
    have hle₂ : ‖lam‖ ≤ ‖lamAbs‖ := lp.norm_mono hr' fun jk ↦ by simp [lamAbs, Real.norm_eq_abs]
    exact le_antisymm hle₁ hle₂
  let xNorm : lp (fun _ : ℕ × ℤ ↦ ℝ) r :=
    ⟨fun jk ↦ ‖BourgainMorreySeq.toDyadicLp x jk‖,
      (lp.memℓp (BourgainMorreySeq.toDyadicLp x)).norm⟩
  have hxNorm_norm : ‖xNorm‖ = ‖x‖ := by
    rw [← BourgainMorreySeq.norm_toDyadicLp x]
    have hle₁ : ‖xNorm‖ ≤ ‖BourgainMorreySeq.toDyadicLp x‖ :=
      lp.norm_mono hr0 fun jk ↦ by simp [xNorm]
    have hle₂ : ‖BourgainMorreySeq.toDyadicLp x‖ ≤ ‖xNorm‖ :=
      lp.norm_mono hr0 fun jk ↦ by simp [xNorm]
    exact le_antisymm hle₁ hle₂
  let term : ℤ × (ℕ × ℤ) → ℝ := fun p ↦ |x p.1| * |lam p.2 * a p.2 p.1|
  have hrow : ∀ jk : ℕ × ℤ,
      Summable (fun m : ℤ ↦ |x m| * |lam jk * a jk m|) ∧
      (∑' m : ℤ, |x m| * |lam jk * a jk m|) ≤ |lam jk| * ‖BourgainMorreySeq.toDyadicLp x jk‖ := by
    intro jk
    refine ⟨summable_of_ne_finset_zero (s := dyadicInterval jk.1 jk.2) fun m hm ↦ ?_, ?_⟩
    · rw [(hdec.1 jk).1 m hm, mul_zero, abs_zero, mul_zero]
    · rw [tsum_eq_sum (s := dyadicInterval jk.1 jk.2) fun m hm ↦ by
        rw [(hdec.1 jk).1 m hm, mul_zero, abs_zero, mul_zero]]
      have hexp_eq :
          ((dyadicInterval jk.1 jk.2).card : ℝ) ^ (p'⁻¹.toReal - q'⁻¹.toReal) =
            dyadicWeight p q jk.1 := by
        rw [dyadicWeight_eq_card_rpow p q jk.1 jk.2,
          inv_toReal_sub_inv_toReal_eq_conj (p := p) (q := q) (p' := p') (q' := q')]
      let xloc : lp (fun _ : dyadicInterval jk.1 jk.2 ↦ ℝ) p :=
        ⟨fun l ↦ |x l.1|, Memℓp.all _⟩
      let aloc : lp (fun _ : dyadicInterval jk.1 jk.2 ↦ ℝ) p' :=
        ⟨fun l ↦ |a jk l.1|, Memℓp.all _⟩
      have hxloc_norm : ‖xloc‖ * dyadicWeight p q jk.1 = ‖BourgainMorreySeq.toDyadicLp x jk‖ := by
        have hw_pos : 0 < dyadicWeight p q jk.1 := dyadicWeight_pos p q jk.1
        have hnorm_eq :
            dyadicWeight p q jk.1 • xloc =
              ⟨fun l ↦ |BourgainMorreySeq.toDyadicLp x jk l|, Memℓp.all _⟩ := by
          ext l
          change dyadicWeight p q jk.1 * |x l.1| = |dyadicWeight p q jk.1 * x l.1|
          rw [abs_mul, abs_of_pos hw_pos]
        have hsm_norm : ‖dyadicWeight p q jk.1 • xloc‖ = dyadicWeight p q jk.1 * ‖xloc‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos]
        have hle₁ :
            ‖(⟨fun l ↦ |BourgainMorreySeq.toDyadicLp x jk l|, Memℓp.all _⟩ :
                lp (fun _ : dyadicInterval jk.1 jk.2 ↦ ℝ) p)‖ ≤
              ‖BourgainMorreySeq.toDyadicLp x jk‖ :=
          lp.norm_mono hp0 fun l ↦ by simp [Real.norm_eq_abs]
        have hle₂ :
            ‖BourgainMorreySeq.toDyadicLp x jk‖ ≤
              ‖(⟨fun l ↦ |BourgainMorreySeq.toDyadicLp x jk l|, Memℓp.all _⟩ :
                lp (fun _ : dyadicInterval jk.1 jk.2 ↦ ℝ) p)‖ :=
          lp.norm_mono hp0 fun l ↦ by simp [Real.norm_eq_abs]
        rw [← hnorm_eq, hsm_norm] at hle₁ hle₂
        have h1 : ‖xloc‖ * dyadicWeight p q jk.1 ≤ ‖BourgainMorreySeq.toDyadicLp x jk‖ := by
          rw [mul_comm]; exact hle₁
        have h2 : ‖BourgainMorreySeq.toDyadicLp x jk‖ ≤ ‖xloc‖ * dyadicWeight p q jk.1 := by
          rw [mul_comm]; exact hle₂
        exact le_antisymm h1 h2
      have haloc_norm : ‖aloc‖ ≤ dyadicWeight p q jk.1 := by
        have h1 : ‖aloc‖ ≤ ‖localLpSlice p' jk.1 jk.2 (a jk)‖ :=
          lp.norm_mono hp' fun l ↦ by simp [aloc, Real.norm_eq_abs]
        exact h1.trans ((hdec.1 jk).2.trans_eq hexp_eq)
      have hholder :
          (∑ m ∈ dyadicInterval jk.1 jk.2, |x m| * |a jk m|) ≤ ‖xloc‖ * ‖aloc‖ := by
        let D := lp.dualEquiv ℝ (dyadicInterval jk.1 jk.2) p' p hp_top
        have hsum_eq :
            (∑ m ∈ dyadicInterval jk.1 jk.2, |x m| * |a jk m|) = D aloc xloc := by
          rw [lp.dualEquiv_apply, tsum_fintype, Finset.univ_eq_attach,
            ← Finset.sum_attach (s := dyadicInterval jk.1 jk.2)
              (f := fun m ↦ |x m| * |a jk m|)]
          refine Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
        rw [hsum_eq]
        have hbd := (D aloc).le_opNorm xloc
        have hD_norm : ‖D aloc‖ = ‖aloc‖ := D.norm_map aloc
        have hnonneg : 0 ≤ D aloc xloc := by
          rw [← hsum_eq]
          exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
        rw [← abs_of_nonneg hnonneg, ← Real.norm_eq_abs]
        exact hbd.trans (by rw [hD_norm, mul_comm])
      calc ∑ m ∈ dyadicInterval jk.1 jk.2, |x m| * |lam jk * a jk m|
          = |lam jk| * ∑ m ∈ dyadicInterval jk.1 jk.2, |x m| * |a jk m| := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [abs_mul]; ring
        _ ≤ |lam jk| * (‖xloc‖ * ‖aloc‖) := mul_le_mul_of_nonneg_left hholder (abs_nonneg _)
        _ ≤ |lam jk| * (‖xloc‖ * dyadicWeight p q jk.1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haloc_norm (norm_nonneg _))
                (abs_nonneg _)
        _ = |lam jk| * ‖BourgainMorreySeq.toDyadicLp x jk‖ := by rw [hxloc_norm]
  have houter_sum : Summable (fun jk : ℕ × ℤ ↦ |lam jk| * ‖BourgainMorreySeq.toDyadicLp x jk‖) ∧
      (∑' jk : ℕ × ℤ, |lam jk| * ‖BourgainMorreySeq.toDyadicLp x jk‖) ≤ ‖x‖ * ‖lam‖ := by
    let B : (ℕ × ℤ) → ℝ →L[ℝ] ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.mul ℝ ℝ
    have hB : ∀ jk : ℕ × ℤ, ‖B jk‖ ≤ ((1 : ℝ≥0) : ℝ) := fun _ ↦ by
      simpa only [NNReal.coe_one] using ContinuousLinearMap.opNorm_mul_le ℝ ℝ
    let prod1 : lp (fun _ : ℕ × ℤ ↦ ℝ) 1 := lp.holder 1 B hB lamAbs xNorm
    have hsum1 : Summable (fun jk : ℕ × ℤ ↦ |lam jk| * ‖BourgainMorreySeq.toDyadicLp x jk‖) := by
      have hs := (lp.memℓp prod1).summable (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
      refine hs.congr fun jk ↦ ?_
      change ‖|lam jk| * ‖BourgainMorreySeq.toDyadicLp x jk‖‖ ^ (1 : ℝ≥0∞).toReal =
        |lam jk| * ‖BourgainMorreySeq.toDyadicLp x jk‖
      rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    refine ⟨hsum1, ?_⟩
    have htsum_eq :
        (∑' jk : ℕ × ℤ, |lam jk| * ‖BourgainMorreySeq.toDyadicLp x jk‖) = ‖prod1‖ := by
      have hhas := lp.hasSum_norm (p := 1) (by simp) prod1
      simp only [ENNReal.toReal_one, Real.rpow_one] at hhas
      rw [← hhas.tsum_eq]
      refine tsum_congr fun jk ↦ ?_
      change |lam jk| * ‖BourgainMorreySeq.toDyadicLp x jk‖ =
        ‖|lam jk| * ‖BourgainMorreySeq.toDyadicLp x jk‖‖
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    rw [htsum_eq]
    have hhold := (lp.holderL (p := r') (q := r) 1 B hB).le_opNorm₂ lamAbs xNorm
    have hnormL : ‖lp.holderL (E := fun _ : ℕ × ℤ ↦ ℝ) (F := fun _ ↦ ℝ)
        (G := fun _ ↦ ℝ) (p := r') (q := r) 1 B hB‖ ≤ ((1 : ℝ≥0) : ℝ) :=
      lp.norm_holderL_le 1 B hB
    calc ‖prod1‖ = ‖lp.holderL 1 B hB lamAbs xNorm‖ := rfl
      _ ≤ ‖lp.holderL (E := fun _ : ℕ × ℤ ↦ ℝ) (F := fun _ ↦ ℝ)
            (G := fun _ ↦ ℝ) (p := r') (q := r) 1 B hB‖ * ‖lamAbs‖ * ‖xNorm‖ := hhold
      _ ≤ 1 * ‖lamAbs‖ * ‖xNorm‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnormL (norm_nonneg _))
              (norm_nonneg _)
      _ = ‖x‖ * ‖lam‖ := by rw [one_mul, hlamAbs_norm, hxNorm_norm, mul_comm]
  have hterm_sym : Summable (fun q : (ℕ × ℤ) × ℤ ↦ term (q.2, q.1)) := by
    rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
    refine ⟨fun jk ↦ (hrow jk).1, ?_⟩
    exact houter_sum.1.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity)
      (fun jk ↦ (hrow jk).2)
  have hterm_prod : Summable term :=
    (Equiv.prodComm ℤ (ℕ × ℤ)).summable_iff.mpr hterm_sym
  have hm_sum : Summable (fun m : ℤ ↦ ∑' jk : ℕ × ℤ, term (m, jk)) := by
    have hswap := (summable_prod_of_nonneg (fun _ ↦ by positivity)).mp hterm_prod
    exact hswap.2
  have hm_abs : Summable (fun m : ℤ ↦ |x m * y m|) := by
    refine hm_sum.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun m ↦ ?_
    have hy_eq : y m = ∑' jk : ℕ × ℤ, lam jk * a jk m := (hdec.2 m).tsum_eq.symm
    have habs_jk : Summable (fun jk : ℕ × ℤ ↦ ‖lam jk * a jk m‖) := by
      simpa only [Real.norm_eq_abs] using (summable_block_series lam hdec.1 m).1
    have hy_le : |y m| ≤ ∑' jk : ℕ × ℤ, |lam jk * a jk m| := by
      rw [hy_eq]
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm habs_jk
    calc |x m * y m| = |x m| * |y m| := abs_mul _ _
      _ ≤ |x m| * ∑' jk : ℕ × ℤ, |lam jk * a jk m| :=
            mul_le_mul_of_nonneg_left hy_le (abs_nonneg _)
      _ = ∑' jk : ℕ × ℤ, term (m, jk) := (tsum_mul_left).symm
  refine ⟨Summable.of_abs hm_abs, ?_⟩
  have htsum_swap :
      (∑' m : ℤ, ∑' jk : ℕ × ℤ, term (m, jk)) =
        ∑' jk : ℕ × ℤ, ∑' m : ℤ, term (m, jk) :=
    (Summable.tsum_comm (f := fun m jk ↦ term (m, jk)) hterm_prod).symm
  have hjk_sum : Summable (fun jk : ℕ × ℤ ↦ ∑' m : ℤ, term (m, jk)) :=
    ((summable_prod_of_nonneg (fun _ ↦ by positivity)).mp hterm_sym).2
  calc ∑' m : ℤ, |x m * y m|
      ≤ ∑' m : ℤ, ∑' jk : ℕ × ℤ, term (m, jk) := by
          refine hm_abs.tsum_le_tsum (fun m ↦ ?_) hm_sum
          have hy_eq : y m = ∑' jk : ℕ × ℤ, lam jk * a jk m := (hdec.2 m).tsum_eq.symm
          have habs_jk : Summable (fun jk : ℕ × ℤ ↦ ‖lam jk * a jk m‖) := by
            simpa only [Real.norm_eq_abs] using (summable_block_series lam hdec.1 m).1
          calc |x m * y m| = |x m| * |y m| := abs_mul _ _
            _ ≤ |x m| * ∑' jk : ℕ × ℤ, |lam jk * a jk m| := by
                  rw [hy_eq]
                  exact mul_le_mul_of_nonneg_left
                    (by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm habs_jk)
                    (abs_nonneg _)
            _ = ∑' jk : ℕ × ℤ, term (m, jk) := tsum_mul_left.symm
    _ = ∑' jk : ℕ × ℤ, ∑' m : ℤ, term (m, jk) := htsum_swap
    _ ≤ ∑' jk : ℕ × ℤ, |lam jk| * ‖BourgainMorreySeq.toDyadicLp x jk‖ :=
          hjk_sum.tsum_le_tsum (fun jk ↦ (hrow jk).2) houter_sum.1
    _ ≤ ‖x‖ * ‖lam‖ := houter_sum.2

/-- Pairing $x \in \ell^p_{q, r}(\mathbb{Z})$ with $y \in \mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$:
the series $m \mapsto x(m) y(m)$ is summable and $|\sum_m x(m) y(m)| \le \|x\| \|y\|$. -/
theorem summable_pairing (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞)
    (x : BourgainMorreySeq p q r) (y : BlockSpace p' q' r') :
    Summable (fun m : ℤ ↦ x m * y m) ∧ |∑' m : ℤ, x m * y m| ≤ ‖x‖ * ‖y‖ := by
  have _ : Fact (q' < p') := ⟨holderConjugate_lt hp₁ hpq hq⟩
  obtain ⟨lam₀, a₀, hdec₀⟩ := y.mem
  have hsum : Summable (fun m : ℤ ↦ x m * y m) :=
    (summable_mul_of_isBlockDecomposition hpq hp₁ hq x hdec₀).1
  refine ⟨hsum, ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hx0 : ‖x‖ = 0
  · have hxzero : x = 0 := norm_eq_zero.mp hx0
    simp [hxzero, hε.le]
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    obtain ⟨lam, a, hdec, hlt⟩ :=
      BlockSpace.exists_isBlockDecomposition_norm_lt (x := y) (ε := ε / ‖x‖) (div_pos hε hx_pos)
    have hbd := (summable_mul_of_isBlockDecomposition hpq hp₁ hq x hdec).2
    have habs : |∑' m : ℤ, x m * y m| ≤ ∑' m : ℤ, |x m * y m| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum.norm
    calc |∑' m : ℤ, x m * y m| ≤ ∑' m : ℤ, |x m * y m| := habs
      _ ≤ ‖x‖ * ‖lam‖ := hbd
      _ ≤ ‖x‖ * (‖y‖ + ε / ‖x‖) := mul_le_mul_of_nonneg_left hlt.le hx_pos.le
      _ = ‖x‖ * ‖y‖ + ε := by field_simp [hx_pos.ne']

/-- The canonical pairing map $x \in \ell^p_{q, r}(\mathbb{Z}) \mapsto L_x \in
(\mathrm{h}^{p'}_{q', r'}(\mathbb{Z}))^*$ defined by $L_x(y) = \sum_{m \in \mathbb{Z}} x(m) y(m)$,
constructed as a continuous linear map of norm at most $1$. -/
def predualCLM [Fact (q' < p')] (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞) :
    BourgainMorreySeq p q r →L[ℝ] StrongDual ℝ (BlockSpace p' q' r') :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        LinearMap.mkContinuous
          { toFun := fun y ↦ ∑' m : ℤ, x m * y m
            map_add' := fun y₁ y₂ ↦ by
              have h₁ := (summable_pairing (p := p) (q := q) (r := r) (p' := p') (q' := q')
                (r' := r') hpq hp₁ hq x y₁).1
              have h₂ := (summable_pairing (p := p) (q := q) (r := r) (p' := p') (q' := q')
                (r' := r') hpq hp₁ hq x y₂).1
              calc ∑' m : ℤ, x m * (y₁ + y₂) m
                  = ∑' m : ℤ, (x m * y₁ m + x m * y₂ m) :=
                      tsum_congr fun m ↦ by rw [BlockSpace.add_apply, mul_add]
                _ = (∑' m : ℤ, x m * y₁ m) + ∑' m : ℤ, x m * y₂ m := h₁.tsum_add h₂
            map_smul' := fun c y ↦ by
              calc ∑' m : ℤ, x m * (c • y) m
                  = ∑' m : ℤ, c * (x m * y m) :=
                      tsum_congr fun m ↦ by rw [BlockSpace.smul_apply]; ring
                _ = c * ∑' m : ℤ, x m * y m := tsum_mul_left }
          ‖x‖
          (fun y ↦ by
            simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs] using
              (summable_pairing hpq hp₁ hq x y).2)
      map_add' := fun x₁ x₂ ↦ by
        ext y
        have h₁ := (summable_pairing (p := p) (q := q) (r := r) (p' := p') (q' := q')
          (r' := r') hpq hp₁ hq x₁ y).1
        have h₂ := (summable_pairing (p := p) (q := q) (r := r) (p' := p') (q' := q')
          (r' := r') hpq hp₁ hq x₂ y).1
        calc ∑' m : ℤ, (x₁ + x₂) m * y m
            = ∑' m : ℤ, (x₁ m * y m + x₂ m * y m) :=
                tsum_congr fun m ↦ by rw [BourgainMorreySeq.add_apply, add_mul]
          _ = (∑' m : ℤ, x₁ m * y m) + ∑' m : ℤ, x₂ m * y m := h₁.tsum_add h₂
      map_smul' := fun c x ↦ by
        ext y
        calc ∑' m : ℤ, (c • x) m * y m
            = ∑' m : ℤ, c * (x m * y m) :=
                tsum_congr fun m ↦ by rw [BourgainMorreySeq.smul_apply]; ring
          _ = c * ∑' m : ℤ, x m * y m := tsum_mul_left }
    1
    (by
      intro x
      rw [one_mul]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg x) (fun y ↦ by
        simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs] using
          (summable_pairing hpq hp₁ hq x y).2))

/-- Evaluation of `predualCLM`: `predualCLM hpq hp₁ hq x y = ∑' m : ℤ, x m * y m`. -/
@[simp, grind =]
theorem predualCLM_apply [Fact (q' < p')] (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞)
    (x : BourgainMorreySeq p q r) (y : BlockSpace p' q' r') :
    predualCLM (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r') hpq hp₁ hq x y =
      ∑' m : ℤ, x m * y m := rfl

/-- Evaluation of `predualCLM` at a canonical unit block vector gives the coordinate `x m`. -/
theorem predualCLM_apply_unitVec [Fact (q' < p')] (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞)
    (x : BourgainMorreySeq p q r) (m : ℤ) :
    predualCLM (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r') hpq hp₁ hq x
        (BlockSpace.unitVec m) = x m := by
  rw [predualCLM_apply]
  have hterm : ∀ l : ℤ, x l * BlockSpace.unitVec (p' := p') (q' := q') (r' := r') m l =
      if l = m then x m else 0 := fun l ↦ by
    rw [BlockSpace.unitVec_apply, unitSeq_apply]
    split_ifs with h
    · subst h; rw [mul_one]
    · rw [mul_zero]
  simp only [hterm, tsum_ite_eq]

/-- **Theorem 6.4** (Pre-duality / `\label{the:preduality}`):
for $1 < p < q < \infty$ and $1 < r < \infty$, the pairing map $x \mapsto L_x$ is a linear
isometric isomorphism
$\ell^p_{q, r}(\mathbb{Z}) \simeq_{\mathrm{li}} (\mathrm{h}^{p'}_{q', r'}(\mathbb{Z}))^*$. -/
def predualEquiv [Fact (q' < p')] (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞)
    (hr₁ : 1 < r) (hr : r ≠ ∞) :
    BourgainMorreySeq p q r ≃ₗᵢ[ℝ] StrongDual ℝ (BlockSpace p' q' r') := by
  have hp : p ≠ ∞ := (hpq.trans hq.lt_top).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp₁).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hp1_lt : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).mpr hp₁
  have hp' : p' ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt p' p).2 hp₁).ne
  have hp'_pos : 0 < p'.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p' p) hp'
  have hr' : r' ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt r' r).2 hr₁).ne
  have hconj_p : p.toReal.HolderConjugate p'.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp hp'
  let L := predualCLM (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r') hpq hp₁ hq
  have h_test_block :
      ∀ (x : ℤ → ℝ) (j : ℕ) (k : ℤ),
        let slice : lp (fun _ : dyadicInterval j k ↦ ℝ) p := ⟨fun l ↦ x l.1, Memℓp.all _⟩
        let blk : ℤ → ℝ := fun m ↦
          if ‖slice‖ = 0 then 0 else
            if m ∈ dyadicInterval j k then
              ((dyadicInterval j k).card : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
                ‖slice‖ ^ (1 - p.toReal) * |x m| ^ (p.toReal - 1) *
                  (if 0 ≤ x m then 1 else -1)
            else 0
        IsDyadicBlock p' q' j k blk ∧
          (∑ m ∈ dyadicInterval j k, x m * blk m) =
            ((dyadicInterval j k).card : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) * ‖slice‖ := by
    intro x j k
    dsimp only
    let slice : lp (fun _ : dyadicInterval j k ↦ ℝ) p := ⟨fun l ↦ x l.1, Memℓp.all _⟩
    let blk : ℤ → ℝ := fun m ↦
      if ‖slice‖ = 0 then 0 else
        if m ∈ dyadicInterval j k then
          ((dyadicInterval j k).card : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
            ‖slice‖ ^ (1 - p.toReal) * |x m| ^ (p.toReal - 1) *
              (if 0 ≤ x m then 1 else -1)
        else 0
    have hcard_pos : 0 < ((dyadicInterval j k).card : ℝ) := by
      rw [card_dyadicInterval]; positivity
    have hsum_slice : ∑ m ∈ dyadicInterval j k, |x m| ^ p.toReal = ‖slice‖ ^ p.toReal := by
      rw [lp.norm_rpow_eq_tsum hp_pos, tsum_fintype, Finset.univ_eq_attach,
        ← Finset.sum_attach (s := dyadicInterval j k) (f := fun m ↦ |x m| ^ p.toReal)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change |x l.1| ^ p.toReal = ‖slice l‖ ^ p.toReal
      rw [Real.norm_eq_abs]
    refine ⟨⟨fun m hm ↦ ?_, ?_⟩, ?_⟩
    · dsimp only [blk]
      by_cases hs0 : ‖slice‖ = 0
      · rw [ite_eq_left hs0]
      · rw [ite_eq_right hs0, ite_eq_right hm]
    · by_cases hs0 : ‖slice‖ = 0
      · have hzero : blk = 0 := by ext m; dsimp [blk]; simp [hs0]
        change ‖localLpSlice p' j k blk‖ ≤ _
        rw [hzero, localLpSlice_zero, lp.norm_zero]
        exact Real.rpow_nonneg hcard_pos.le _
      · have hs_pos : 0 < ‖slice‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs0)
        change ‖localLpSlice p' j k blk‖ ≤ _
        rw [norm_localLpSlice_eq hp']
        have hsum_blk :
            ∑ m ∈ dyadicInterval j k, |blk m| ^ p'.toReal =
              (((dyadicInterval j k).card : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal)) ^ p'.toReal := by
          have hexp_pm1 : (p.toReal - 1) * p'.toReal = p.toReal := hconj_p.sub_one_mul_conj
          have hterm_eq : ∀ m ∈ dyadicInterval j k,
              |blk m| ^ p'.toReal =
                (((dyadicInterval j k).card : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
                  ‖slice‖ ^ (1 - p.toReal)) ^ p'.toReal * |x m| ^ p.toReal := by
            intro m hm
            dsimp only [blk]
            rw [ite_eq_right hs0, ite_eq_left hm, abs_mul, abs_mul, abs_mul]
            have hsign_abs : |(if 0 ≤ x m then (1 : ℝ) else -1)| = 1 := by
              split_ifs <;> norm_num
            have hnn_a : 0 ≤ ((dyadicInterval j k).card : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
                ‖slice‖ ^ (1 - p.toReal) :=
              mul_nonneg (Real.rpow_nonneg hcard_pos.le _) (Real.rpow_nonneg (norm_nonneg _) _)
            have hnn_b : 0 ≤ |x m| ^ (p.toReal - 1) := Real.rpow_nonneg (abs_nonneg _) _
            rw [hsign_abs, mul_one,
              abs_of_nonneg (Real.rpow_nonneg hcard_pos.le _),
              abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
              abs_of_nonneg hnn_b,
              Real.mul_rpow hnn_a hnn_b,
              ← Real.rpow_mul (abs_nonneg _), hexp_pm1]
          rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, hsum_slice,
            Real.mul_rpow (Real.rpow_nonneg hcard_pos.le _) (Real.rpow_nonneg (norm_nonneg _) _),
            mul_assoc, ← Real.rpow_mul hs_pos.le, ← Real.rpow_add hs_pos]
          have hexp0 : (1 - p.toReal) * p'.toReal + p.toReal = 0 := by
            have := hconj_p.sub_one_mul_conj
            linarith
          rw [hexp0, Real.rpow_zero, mul_one]
        rw [hsum_blk, ← Real.rpow_mul (Real.rpow_nonneg hcard_pos.le _),
          mul_one_div_cancel hp'_pos.ne', Real.rpow_one,
          inv_toReal_sub_inv_toReal_eq_conj (p := p) (q := q) (p' := p') (q' := q')]
    · by_cases hs0 : ‖slice‖ = 0
      · have hs_zero : slice = 0 := norm_eq_zero.mp hs0
        have hx_zero : ∀ m ∈ dyadicInterval j k, x m = 0 := fun m hm ↦
          congr_arg (fun z : lp (fun _ : dyadicInterval j k ↦ ℝ) p ↦ z ⟨m, hm⟩) hs_zero
        rw [hs0, mul_zero]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [hx_zero m hm, zero_mul]
      · have hs_pos : 0 < ‖slice‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs0)
        have hterm : ∀ m ∈ dyadicInterval j k,
            x m * blk m =
              ((dyadicInterval j k).card : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
                ‖slice‖ ^ (1 - p.toReal) * |x m| ^ p.toReal := by
          intro m hm
          dsimp only [blk]
          rw [ite_eq_right hs0, ite_eq_left hm]
          have hsign : x m * (if 0 ≤ x m then (1 : ℝ) else -1) = |x m| := by
            split_ifs with h0
            · rw [mul_one, abs_of_nonneg h0]
            · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h0)]
          calc x m * (((dyadicInterval j k).card : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
                  ‖slice‖ ^ (1 - p.toReal) * |x m| ^ (p.toReal - 1) *
                    (if 0 ≤ x m then 1 else -1))
              = ((dyadicInterval j k).card : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
                  ‖slice‖ ^ (1 - p.toReal) *
                    (|x m| ^ (p.toReal - 1) * (x m * (if 0 ≤ x m then 1 else -1))) := by ring
            _ = ((dyadicInterval j k).card : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
                  ‖slice‖ ^ (1 - p.toReal) * (|x m| ^ (p.toReal - 1) * |x m|) := by rw [hsign]
            _ = ((dyadicInterval j k).card : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
                  ‖slice‖ ^ (1 - p.toReal) * |x m| ^ p.toReal := by
                  congr 1
                  by_cases hxm0 : |x m| = 0
                  · simp [hxm0, Real.zero_rpow hp_pos.ne', Real.zero_rpow (sub_pos.mpr hp1_lt).ne']
                  · have hxm_pos : 0 < |x m| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hxm0)
                    conv_lhs => rhs; rw [← Real.rpow_one |x m|]
                    rw [← Real.rpow_add hxm_pos, sub_add_cancel]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum_slice, mul_assoc,
          ← Real.rpow_add hs_pos]
        have hexp1 : 1 - p.toReal + p.toReal = 1 := sub_add_cancel 1 p.toReal
        rw [hexp1, Real.rpow_one]
  have hnorm_of_test :
      ∀ (f : StrongDual ℝ (BlockSpace p' q' r')) (x : ℤ → ℝ),
        (∀ m : ℤ, f (BlockSpace.unitVec m) = x m) →
        ∃ hx : MemBourgainMorrey p q r x, ‖(⟨x, hx⟩ : BourgainMorreySeq p q r)‖ ≤ ‖f‖ := by
    intro f x hf_eval
    have hr'₁ : 1 < r' := (ENNReal.HolderConjugate.lt_top_iff_one_lt r r').1 hr.lt_top
    let α : ℕ × ℤ → ℝ := fun jk ↦
      ((dyadicInterval jk.1 jk.2).card : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
        ‖(⟨fun l ↦ x l.1, Memℓp.all _⟩ : lp (fun _ : dyadicInterval jk.1 jk.2 ↦ ℝ) p)‖
    have htest : ∀ γ : ℕ × ℤ →₀ ℝ,
        |∑ jk ∈ γ.support, α jk * γ jk| ≤
          ‖f‖ * ‖(⟨⇑γ, memℓp_finsupp γ⟩ : lp (fun _ : ℕ × ℤ ↦ ℝ) r')‖ := by
      intro γ
      let blk : ℕ × ℤ → ℤ → ℝ := fun jk m ↦
        let slice : lp (fun _ : dyadicInterval jk.1 jk.2 ↦ ℝ) p := ⟨fun l ↦ x l.1, Memℓp.all _⟩
        if ‖slice‖ = 0 then 0 else
          if m ∈ dyadicInterval jk.1 jk.2 then
            ((dyadicInterval jk.1 jk.2).card : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
              ‖slice‖ ^ (1 - p.toReal) * |x m| ^ (p.toReal - 1) *
                (if 0 ≤ x m then 1 else -1)
          else 0
      have hblk_prop := fun jk : ℕ × ℤ ↦ h_test_block x jk.1 jk.2
      let y : BlockSpace p' q' r' :=
        ∑ jk ∈ γ.support, γ jk • BlockSpace.ofDyadicBlock (r' := r') (hblk_prop jk).1
      have hsum_eq : ∑ jk ∈ γ.support, α jk * γ jk = f y := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun jk _ ↦ ?_
        rw [map_smul, smul_eq_mul]
        have hblk_fs :
            BlockSpace.ofDyadicBlock (p' := p') (q' := q') (r' := r') (hblk_prop jk).1 =
              ∑ m ∈ dyadicInterval jk.1 jk.2, blk jk m • BlockSpace.unitVec m := by
          ext m
          change blk jk m = (∑ m ∈ dyadicInterval jk.1 jk.2, blk jk m •
            BlockSpace.unitVec (p' := p') (q' := q') (r' := r') m) m
          rw [BlockSpace.sum_apply]
          by_cases hm : m ∈ dyadicInterval jk.1 jk.2
          · rw [Finset.sum_eq_single m]
            · simp [BlockSpace.unitVec_apply, unitSeq_self]
            · intro l _ hlm; simp [BlockSpace.unitVec_apply, unitSeq_of_ne (Ne.symm hlm)]
            · intro hnot; exact False.elim (hnot hm)
          · rw [Finset.sum_eq_zero]
            · exact (hblk_prop jk).1.1 m hm
            · intro l hl
              have hml : m ≠ l := fun h ↦ hm (h ▸ hl)
              simp [BlockSpace.unitVec_apply, unitSeq_of_ne hml]
        rw [hblk_fs, map_sum]
        have hf_blk :
            (∑ m ∈ dyadicInterval jk.1 jk.2, f (blk jk m • BlockSpace.unitVec m)) = α jk := by
          calc ∑ m ∈ dyadicInterval jk.1 jk.2, f (blk jk m • BlockSpace.unitVec m)
              = ∑ m ∈ dyadicInterval jk.1 jk.2, x m * blk jk m := by
                  refine Finset.sum_congr rfl fun m _ ↦ ?_
                  rw [map_smul, smul_eq_mul, hf_eval m, mul_comm]
            _ = α jk := (hblk_prop jk).2
        rw [hf_blk, mul_comm]
      let lamγ : lp (fun _ : ℕ × ℤ ↦ ℝ) r' := ⟨⇑γ, memℓp_finsupp γ⟩
      have hy_dec : IsBlockDecomposition p' q' r' ⇑y lamγ blk := by
        refine ⟨fun jk ↦ (hblk_prop jk).1, fun m ↦ ?_⟩
        have hterm : ∀ jk : ℕ × ℤ,
            lamγ jk * blk jk m = if jk ∈ γ.support then γ jk * blk jk m else 0 := fun jk ↦ by
          change γ jk * blk jk m = _
          by_cases hjk : jk ∈ γ.support
          · rw [ite_eq_left hjk]
          · rw [ite_eq_right hjk, Finsupp.notMem_support_iff.mp hjk, zero_mul]
        have hy_m : y m = ∑ jk ∈ γ.support, γ jk * blk jk m := by
          simp only [y, BlockSpace.sum_apply, BlockSpace.smul_apply, BlockSpace.ofDyadicBlock_apply]
          rfl
        have hsum_ite : HasSum (fun jk : ℕ × ℤ ↦ if jk ∈ γ.support then γ jk * blk jk m else 0)
            (∑ jk ∈ γ.support, γ jk * blk jk m) := by
          have hsub : ∑ jk ∈ γ.support, (if jk ∈ γ.support then γ jk * blk jk m else 0) =
              ∑ jk ∈ γ.support, γ jk * blk jk m :=
            Finset.sum_congr rfl fun jk hjk ↦ ite_eq_left hjk
          rw [← hsub]
          exact hasSum_sum_of_ne_finset_zero (s := γ.support)
            (f := fun jk ↦ if jk ∈ γ.support then γ jk * blk jk m else 0)
            fun jk hjk ↦ ite_eq_right hjk
        rw [hy_m]
        exact hsum_ite.congr_fun hterm
      have hy_le : ‖y‖ ≤ ‖lamγ‖ := BlockSpace.norm_le_of_isBlockDecomposition hy_dec
      rw [hsum_eq]
      have hfy : |f y| ≤ ‖f‖ * ‖y‖ := by
        simpa only [Real.norm_eq_abs] using f.le_opNorm y
      exact hfy.trans (mul_le_mul_of_nonneg_left hy_le (norm_nonneg f))
    obtain ⟨hα, hα_norm⟩ := memℓp_conj_of_forall_finsupp_sum_le
      (r' := r) hr'₁ α (norm_nonneg f) htest
    have hx_mem : MemBourgainMorrey p q r x := by
      rw [memBourgainMorrey_def]
      refine hα.mono' fun jk ↦ ?_
      change ‖dyadicSlice p q x jk‖ ≤ ‖α jk‖
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have heq : ‖dyadicSlice p q x jk‖ = α jk := by
        rw [norm_dyadicSlice_eq hp, dyadicWeight_eq_card_rpow p q jk.1 jk.2]
        congr 1
        rw [lp.norm_eq_tsum_rpow hp_pos, tsum_fintype, Finset.univ_eq_attach,
          ← Finset.sum_attach (s := dyadicInterval jk.1 jk.2) (f := fun l ↦ |x l| ^ p.toReal)]
        rfl
      exact heq.le
    refine ⟨hx_mem, ?_⟩
    rw [← BourgainMorreySeq.norm_toDyadicLp ⟨x, hx_mem⟩]
    have hle_slice : ∀ jk : ℕ × ℤ,
        ‖BourgainMorreySeq.toDyadicLp (⟨x, hx_mem⟩ : BourgainMorreySeq p q r) jk‖ ≤
          ‖(⟨α, hα⟩ : lp (fun _ : ℕ × ℤ ↦ ℝ) r) jk‖ := fun jk ↦ by
      have heq : ‖dyadicSlice p q x jk‖ = α jk := by
        rw [norm_dyadicSlice_eq hp, dyadicWeight_eq_card_rpow p q jk.1 jk.2]
        congr 1
        rw [lp.norm_eq_tsum_rpow hp_pos, tsum_fintype, Finset.univ_eq_attach,
          ← Finset.sum_attach (s := dyadicInterval jk.1 jk.2) (f := fun l ↦ |x l| ^ p.toReal)]
        rfl
      change ‖dyadicSlice p q x jk‖ ≤ |α jk|
      rw [heq]
      exact le_abs_self _
    have hr0 : r ≠ 0 := (zero_lt_one.trans hr₁).ne'
    exact (lp.norm_mono hr0 hle_slice).trans hα_norm
  have hnorm_map : ∀ x : BourgainMorreySeq p q r, ‖L x‖ = ‖x‖ := fun x ↦ by
    refine le_antisymm ?_ ?_
    · simpa only [one_mul] using (L.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right
          (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg x))
    · obtain ⟨hx_mem, hx_norm⟩ :=
        hnorm_of_test (L x) (⇑x) (fun m ↦ predualCLM_apply_unitVec hpq hp₁ hq x m)
      have heq : (⟨⇑x, hx_mem⟩ : BourgainMorreySeq p q r) = x := by ext m; rfl
      exact heq ▸ hx_norm
  refine LinearIsometryEquiv.ofSurjective
    { toLinearMap := L.toLinearMap, norm_map' := hnorm_map } fun f ↦ ?_
  let xfun : ℤ → ℝ := fun m ↦ f (BlockSpace.unitVec m)
  obtain ⟨hx_mem, _⟩ := hnorm_of_test f xfun (fun _ ↦ rfl)
  let x : BourgainMorreySeq p q r := ⟨xfun, hx_mem⟩
  refine ⟨x, ?_⟩
  ext y
  have hf_agree : ∀ g : finitelySupportedSeq,
      L x (BlockSpace.ofFinitelySupported g) = f (BlockSpace.ofFinitelySupported g) := by
    intro g
    classical
    let s : Finset ℤ := (mem_finitelySupportedSeq_iff_support_finite.mp g.2).toFinset
    have hg_eq : BlockSpace.ofFinitelySupported (p' := p') (q' := q') (r' := r') g =
        ∑ m ∈ s, g.1 m • BlockSpace.unitVec m := by
      ext n
      change BlockSpace.ofFinitelySupported (p' := p') (q' := q') (r' := r') g n =
        (∑ m ∈ s, g.1 m • BlockSpace.unitVec (p' := p') (q' := q') (r' := r') m) n
      rw [BlockSpace.ofFinitelySupported_apply, BlockSpace.sum_apply]
      by_cases hn : n ∈ s
      · rw [Finset.sum_eq_single n]
        · simp [BlockSpace.unitVec_apply, unitSeq_self]
        · intro m _ hmn; simp [BlockSpace.unitVec_apply, unitSeq_of_ne (Ne.symm hmn)]
        · intro hnot; exact absurd hn hnot
      · have hn0 : g.1 n = 0 := by
          by_contra hne
          exact hn ((mem_finitelySupportedSeq_iff_support_finite.mp g.2).mem_toFinset.mpr hne)
        rw [hn0, Finset.sum_eq_zero]
        intro m hm
        have hnm : n ≠ m := fun h ↦ hn (h ▸ hm)
        simp [BlockSpace.unitVec_apply, unitSeq_of_ne hnm]
    rw [hg_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, map_smul]
    change g.1 m * L x (BlockSpace.unitVec m) = g.1 m * f (BlockSpace.unitVec m)
    rw [predualCLM_apply_unitVec]
    rfl
  exact ((BlockSpace.denseRange_ofFinitelySupported (p' := p') (q' := q') (r' := r') hr').equalizer
    (L x).continuous f.continuous (funext hf_agree)).symm ▸ rfl

/-- Evaluation of `predualEquiv`. -/
@[simp, grind =]
theorem predualEquiv_apply [Fact (q' < p')] (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞)
    (hr₁ : 1 < r) (hr : r ≠ ∞) (x : BourgainMorreySeq p q r) (y : BlockSpace p' q' r') :
    predualEquiv (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
        hpq hp₁ hq hr₁ hr x y = ∑' m : ℤ, x m * y m := by
  have hfun : (predualEquiv (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
      hpq hp₁ hq hr₁ hr : BourgainMorreySeq p q r → StrongDual ℝ (BlockSpace p' q' r')) =
      predualCLM hpq hp₁ hq := by
    dsimp only [predualEquiv]
    exact LinearIsometryEquiv.coe_ofSurjective _ _
  have hx := congrFun hfun x
  rw [hx]
  rfl

/-- Evaluation of the inverse `(predualEquiv ...).symm f` at coordinate `m`. -/
@[simp, grind =]
theorem predualEquiv_symm_apply [Fact (q' < p')] (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞)
    (hr₁ : 1 < r) (hr : r ≠ ∞) (f : StrongDual ℝ (BlockSpace p' q' r')) (m : ℤ) :
    ((predualEquiv (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
        hpq hp₁ hq hr₁ hr).symm f) m = f (BlockSpace.unitVec m) := by
  have h := congrArg (fun g : StrongDual ℝ (BlockSpace p' q' r') ↦ g (BlockSpace.unitVec m))
    ((predualEquiv (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
      hpq hp₁ hq hr₁ hr).apply_symm_apply f)
  rw [predualEquiv_apply] at h
  have htsum :
      (∑' l : ℤ, ((predualEquiv (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
          hpq hp₁ hq hr₁ hr).symm f) l * BlockSpace.unitVec (p' := p') (q' := q') (r' := r') m l) =
        ((predualEquiv (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
          hpq hp₁ hq hr₁ hr).symm f) m := by
    have hterm : ∀ l : ℤ,
        ((predualEquiv (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
          hpq hp₁ hq hr₁ hr).symm f) l * BlockSpace.unitVec (p' := p') (q' := q') (r' := r') m l =
          if l = m then ((predualEquiv (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
            hpq hp₁ hq hr₁ hr).symm f) m else 0 := fun l ↦ by
      rw [BlockSpace.unitVec_apply, unitSeq_apply]
      split_ifs with hl
      · subst hl; rw [mul_one]
      · rw [mul_zero]
    simp only [hterm, tsum_ite_eq]
  exact htsum.symm.trans h

end Preduality

section ReflexivityAndDuality

variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]

private theorem lp_pi_lp_surjective_inclusionInDoubleDual
    (hp₁ : 1 < p) (hp : p ≠ ∞) (hr₁ : 1 < r) (hr : r ≠ ∞) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
      (lp (fun jk : ℕ × ℤ ↦ lp (fun _ : dyadicInterval jk.1 jk.2 ↦ ℝ) p) r)) := by
  have _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have _ : Fact (1 ≤ r.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ r⟩
  have hp' : p.conjExponent ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ p).2 hp₁).ne
  have hr' : r.conjExponent ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ r).2 hr₁).ne
  let E : ℕ × ℤ → Type := fun jk ↦ lp (fun _ : dyadicInterval jk.1 jk.2 ↦ ℝ) p
  let E' : ℕ × ℤ → Type := fun jk ↦ lp (fun _ : dyadicInterval jk.1 jk.2 ↦ ℝ) p.conjExponent
  let ev (jk : ℕ × ℤ) : E' jk →L[ℝ] E jk →L[ℝ] ℝ :=
    (lp.dualEquiv ℝ (dyadicInterval jk.1 jk.2)
      p.conjExponent p hp).toContinuousLinearEquiv.toContinuousLinearMap
  have hev_norm : ∀ jk : ℕ × ℤ, ‖ev jk‖ ≤ ((1 : ℝ≥0) : ℝ) := fun jk ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
      rw [NNReal.coe_one, one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b ↦ by
        have hbd := (ev jk a).le_opNorm b
        have hnm : ‖ev jk a‖ = ‖a‖ :=
          (lp.dualEquiv ℝ (dyadicInterval jk.1 jk.2) p.conjExponent p hp).norm_map a
        exact hbd.trans_eq (by rw [hnm])
  let ev' (jk : ℕ × ℤ) : E jk →L[ℝ] E' jk →L[ℝ] ℝ :=
    (lp.dualEquiv ℝ (dyadicInterval jk.1 jk.2)
      p p.conjExponent hp').toContinuousLinearEquiv.toContinuousLinearMap
  have hev'_norm : ∀ jk : ℕ × ℤ, ‖ev' jk‖ ≤ ((1 : ℝ≥0) : ℝ) := fun jk ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun b ↦ by
      rw [NNReal.coe_one, one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b) fun a ↦ by
        have hbd := (ev' jk b).le_opNorm a
        have hnm : ‖ev' jk b‖ = ‖b‖ :=
          (lp.dualEquiv ℝ (dyadicInterval jk.1 jk.2) p p.conjExponent hp').norm_map b
        exact hbd.trans_eq (by rw [hnm])
  let P : lp E' r.conjExponent →L[ℝ] StrongDual ℝ (lp E r) :=
    lp.dualPairing r.conjExponent r ev hev_norm
  let P' : lp E r →L[ℝ] StrongDual ℝ (lp E' r.conjExponent) :=
    lp.dualPairing r r.conjExponent ev' hev'_norm
  have hP_eval : ∀ (a : lp E' r.conjExponent) (jk : ℕ × ℤ) (u : E jk),
      P a (lp.single r jk u) = ev jk (a jk) u := fun a jk u ↦ by
    rw [lp.dualPairing_apply]
    have hterm : ∀ jk' : ℕ × ℤ, ev jk' (a jk') (lp.single r jk u jk') =
        if jk' = jk then ev jk (a jk) u else 0 := fun jk' ↦ by
      by_cases h : jk' = jk
      · subst h; simp
      · rw [ite_eq_right h, lp.single_apply_ne _ _ _ h, map_zero]
    simp only [hterm, tsum_ite_eq]
  have hP'_eval : ∀ (b : lp E r) (jk : ℕ × ℤ) (v : E' jk),
      P' b (lp.single r.conjExponent jk v) = ev' jk (b jk) v := fun b jk v ↦ by
    rw [lp.dualPairing_apply]
    have hterm : ∀ jk' : ℕ × ℤ, ev' jk' (b jk') (lp.single r.conjExponent jk v jk') =
        if jk' = jk then ev' jk (b jk) v else 0 := fun jk' ↦ by
      by_cases h : jk' = jk
      · subst h; simp
      · rw [ite_eq_right h, lp.single_apply_ne _ _ _ h, map_zero]
    simp only [hterm, tsum_ite_eq]
  have hP_surj : Function.Surjective P := by
    intro f
    let a_jk : ∀ jk : ℕ × ℤ, E' jk := fun jk ↦
      (lp.dualEquiv ℝ (dyadicInterval jk.1 jk.2) p.conjExponent p hp).symm
        (f.comp (lp.singleContinuousLinearMap ℝ E r jk))
    have ha_mem : Memℓp a_jk r.conjExponent := by
      have hr'_pos : 0 < r.conjExponent.toReal :=
        ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero _ r) hr'
      have hfin : ∀ s : Finset (ℕ × ℤ), ∑ jk ∈ s, ‖a_jk jk‖ ^ r.conjExponent.toReal ≤
          ‖f‖ ^ r.conjExponent.toReal := by
        intro s
        let α : ℕ × ℤ → ℝ := fun jk ↦ ‖a_jk jk‖
        have htest_s :
            ∀ γ : ℕ × ℤ →₀ ℝ,
              |∑ jk ∈ γ.support, α jk * γ jk| ≤
                ‖f‖ * ‖(⟨⇑γ, memℓp_finsupp γ⟩ : lp (fun _ : ℕ × ℤ ↦ ℝ) r)‖ := by
          intro γ
          have hextr : ∀ jk : ℕ × ℤ, ∃ u : E jk, ‖u‖ ≤ 1 ∧
              f (lp.single r jk u) = ‖a_jk jk‖ := by
            intro jk
            by_cases ha0 : ‖a_jk jk‖ = 0
            · refine ⟨0, by simp, ?_⟩
              simp [ha0]
            · let a₀ : E' jk := a_jk jk
              have ha₀_pos : 0 < ‖a₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha0)
              have hp_pos : 0 < p.toReal :=
                ENNReal.toReal_pos (zero_lt_one.trans hp₁).ne' hp
              have hp'_pos : 0 < p.conjExponent.toReal :=
                ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero _ p) hp'
              have hconj_p : p.toReal.HolderConjugate p.conjExponent.toReal :=
                ENNReal.HolderConjugate.toReal_of_ne_top hp hp'
              let ufun : dyadicInterval jk.1 jk.2 → ℝ := fun l ↦
                (if 0 ≤ a₀ l then (1 : ℝ) else -1) *
                  (|a₀ l| ^ (p.conjExponent.toReal - 1)) * ‖a₀‖ ^ (1 - p.conjExponent.toReal)
              let u : E jk := ⟨ufun, Memℓp.all _⟩
              have hu_norm : ‖u‖ = 1 := by
                have hsum_a : ∑ l : dyadicInterval jk.1 jk.2,
                    |a₀ l| ^ p.conjExponent.toReal = ‖a₀‖ ^ p.conjExponent.toReal := by
                  rw [lp.norm_rpow_eq_tsum hp'_pos, tsum_fintype]
                  exact Finset.sum_congr rfl fun l _ ↦ by simp [Real.norm_eq_abs]
                rw [← Real.rpow_left_inj (norm_nonneg u) zero_le_one hp_pos.ne']
                rw [lp.norm_rpow_eq_tsum hp_pos, tsum_fintype, Real.one_rpow]
                have hterm : ∀ l : dyadicInterval jk.1 jk.2,
                    ‖u l‖ ^ p.toReal =
                      (|a₀ l| ^ p.conjExponent.toReal) *
                        (‖a₀‖ ^ ((1 - p.conjExponent.toReal) * p.toReal)) := by
                  intro l
                  change |ufun l| ^ p.toReal = _
                  dsimp only [ufun]
                  have hs_abs : |(if 0 ≤ a₀ l then (1 : ℝ) else -1)| = 1 := by
                    split_ifs <;> norm_num
                  have hnn₁ : 0 ≤ |a₀ l| ^ (p.conjExponent.toReal - 1) :=
                    Real.rpow_nonneg (abs_nonneg _) _
                  have hnn₂ : 0 ≤ ‖a₀‖ ^ (1 - p.conjExponent.toReal) :=
                    Real.rpow_nonneg (norm_nonneg _) _
                  rw [abs_mul, abs_mul, hs_abs, one_mul,
                    abs_of_nonneg hnn₁, abs_of_nonneg hnn₂,
                    Real.mul_rpow hnn₁ hnn₂,
                    ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (norm_nonneg _),
                    hconj_p.symm.sub_one_mul_conj]
                simp_rw [hterm, ← Finset.sum_mul, hsum_a, ← Real.rpow_add ha₀_pos]
                have hexp0 :
                    p.conjExponent.toReal + (1 - p.conjExponent.toReal) * p.toReal = 0 := by
                  have := hconj_p.symm.sub_one_mul_conj
                  linarith
                rw [hexp0, Real.rpow_zero]
              have hu_pair : (lp.dualEquiv ℝ (dyadicInterval jk.1 jk.2) p.conjExponent p hp) a₀ u =
                  ‖a₀‖ := by
                rw [lp.dualEquiv_apply, tsum_fintype]
                have hterm : ∀ l : dyadicInterval jk.1 jk.2,
                    a₀ l * u l =
                      (|a₀ l| ^ p.conjExponent.toReal) * ‖a₀‖ ^ (1 - p.conjExponent.toReal) := by
                  intro l
                  change a₀ l * ufun l = _
                  dsimp only [ufun]
                  have hsign : a₀ l * (if 0 ≤ a₀ l then (1 : ℝ) else -1) = |a₀ l| := by
                    split_ifs with h0
                    · rw [mul_one, abs_of_nonneg h0]
                    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h0)]
                  calc a₀ l * ((if 0 ≤ a₀ l then (1 : ℝ) else -1) *
                          |a₀ l| ^ (p.conjExponent.toReal - 1) * ‖a₀‖ ^ (1 - p.conjExponent.toReal))
                      = ((a₀ l * (if 0 ≤ a₀ l then (1 : ℝ) else -1)) *
                          |a₀ l| ^ (p.conjExponent.toReal - 1)) *
                            ‖a₀‖ ^ (1 - p.conjExponent.toReal) := by
                          ring
                    _ = (|a₀ l| * |a₀ l| ^ (p.conjExponent.toReal - 1)) *
                          ‖a₀‖ ^ (1 - p.conjExponent.toReal) := by rw [hsign]
                    _ = (|a₀ l| ^ p.conjExponent.toReal) * ‖a₀‖ ^ (1 - p.conjExponent.toReal) := by
                          congr 1
                          by_cases h0 : |a₀ l| = 0
                          · simp [h0, Real.zero_rpow hp'_pos.ne',
                              Real.zero_rpow (sub_pos.mpr hconj_p.symm.lt).ne']
                          · have hpos : 0 < |a₀ l| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
                            conv_lhs => lhs; rw [← Real.rpow_one |a₀ l|]
                            rw [← Real.rpow_add hpos, add_sub_cancel]
                simp_rw [hterm, ← Finset.sum_mul]
                have hsum_a : ∑ l : dyadicInterval jk.1 jk.2,
                    |a₀ l| ^ p.conjExponent.toReal = ‖a₀‖ ^ p.conjExponent.toReal := by
                  rw [lp.norm_rpow_eq_tsum hp'_pos, tsum_fintype]
                  exact Finset.sum_congr rfl fun l _ ↦ by simp [Real.norm_eq_abs]
                rw [hsum_a, ← Real.rpow_add ha₀_pos, add_sub_cancel, Real.rpow_one]
              refine ⟨u, hu_norm.le, ?_⟩
              have hcomp : f (lp.single r jk u) =
                  (f.comp (lp.singleContinuousLinearMap ℝ E r jk)) u := rfl
              let Edual := lp.dualEquiv ℝ (dyadicInterval jk.1 jk.2) p.conjExponent p hp
              rw [hcomp, ← Edual.apply_symm_apply
                (f.comp (lp.singleContinuousLinearMap ℝ E r jk))]
              exact hu_pair
          choose u hu_norm hu_eval using hextr
          let v : lp E r := ∑ jk ∈ γ.support, γ jk • lp.single r jk (u jk)
          have hsum_v : ∑ jk ∈ γ.support, α jk * γ jk = f v := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun jk _ ↦ ?_
            rw [map_smul, smul_eq_mul, hu_eval jk, mul_comm]
          have hv_norm : ‖v‖ ≤ ‖(⟨⇑γ, memℓp_finsupp γ⟩ : lp (fun _ : ℕ × ℤ ↦ ℝ) r)‖ := by
            have hr0 : r ≠ 0 := (zero_lt_one.trans hr₁).ne'
            have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
            refine lp.norm_le_of_forall_sum_le hr_pos (norm_nonneg _) fun t ↦ ?_
            have hterm : ∀ jk : ℕ × ℤ, ‖v jk‖ ^ r.toReal ≤ |γ jk| ^ r.toReal := fun jk ↦ by
              have hvjk : v jk = if jk ∈ γ.support then γ jk • u jk else 0 := by
                have hsum_fn : (∑ jk' ∈ γ.support, γ jk' • lp.single r jk' (u jk')) jk =
                    ∑ jk' ∈ γ.support, (γ jk' • lp.single r jk' (u jk')) jk := by
                  rw [lp.coeFn_sum, Finset.sum_apply]
                change (∑ jk' ∈ γ.support, γ jk' • lp.single r jk' (u jk')) jk = _
                rw [hsum_fn]
                by_cases hjk : jk ∈ γ.support
                · rw [ite_eq_left hjk, Finset.sum_eq_single jk]
                  · simp
                  · intro jk' _ hne
                    change γ jk' • lp.single r jk' (u jk') jk = 0
                    rw [lp.single_apply_ne _ _ _ (Ne.symm hne), smul_zero]
                  · intro hnot; exact False.elim (hnot hjk)
                · rw [ite_eq_right hjk, Finset.sum_eq_zero]
                  intro jk' hjk'
                  have hne : jk ≠ jk' := fun h ↦ hjk (h ▸ hjk')
                  change γ jk' • lp.single r jk' (u jk') jk = 0
                  rw [lp.single_apply_ne _ _ _ hne, smul_zero]
              rw [hvjk]
              split_ifs
              · rw [norm_smul, Real.norm_eq_abs]
                refine Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) (norm_nonneg _)) ?_ hr_pos.le
                exact mul_le_of_le_one_right (abs_nonneg _) (hu_norm jk)
              · rw [norm_zero, Real.zero_rpow hr_pos.ne']
                exact Real.rpow_nonneg (abs_nonneg _) _
            let γlp : lp (fun _ : ℕ × ℤ ↦ ℝ) r := ⟨⇑γ, memℓp_finsupp γ⟩
            calc ∑ jk ∈ t, ‖v jk‖ ^ r.toReal
                ≤ ∑ jk ∈ t, |γ jk| ^ r.toReal := Finset.sum_le_sum fun jk _ ↦ hterm jk
              _ = ∑ jk ∈ t, ‖γlp jk‖ ^ r.toReal :=
                    Finset.sum_congr rfl fun jk _ ↦ by simp [γlp, Real.norm_eq_abs]
              _ ≤ ‖γlp‖ ^ r.toReal := lp.sum_rpow_le_norm_rpow hr_pos γlp t
          rw [hsum_v]
          have hfv : |f v| ≤ ‖f‖ * ‖v‖ := by
            simpa only [Real.norm_eq_abs] using f.le_opNorm v
          exact hfv.trans (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg f))
        obtain ⟨hα, hα_norm⟩ := memℓp_conj_of_forall_finsupp_sum_le
          (r' := r.conjExponent) hr₁ α (norm_nonneg f) htest_s
        have hs_le := lp.sum_rpow_le_norm_rpow hr'_pos ⟨α, hα⟩ s
        have hnorm_pow :
            ‖(⟨α, hα⟩ : lp (fun _ : ℕ × ℤ ↦ ℝ) r.conjExponent)‖ ^ r.conjExponent.toReal ≤
              ‖f‖ ^ r.conjExponent.toReal :=
          Real.rpow_le_rpow (norm_nonneg _) hα_norm hr'_pos.le
        have hsum_eq :
            ∑ jk ∈ s, ‖a_jk jk‖ ^ r.conjExponent.toReal =
              ∑ jk ∈ s, ‖(⟨α, hα⟩ : lp (fun _ : ℕ × ℤ ↦ ℝ) r.conjExponent) jk‖ ^
                r.conjExponent.toReal :=
          Finset.sum_congr rfl fun jk _ ↦ by
            simp only [α, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        rw [hsum_eq]
        exact hs_le.trans hnorm_pow
      exact memℓp_gen' hfin
    refine ⟨⟨a_jk, ha_mem⟩, ContinuousLinearMap.ext fun x ↦ ?_⟩
    have hagree : ∀ (jk : ℕ × ℤ) (u : E jk), P ⟨a_jk, ha_mem⟩ (lp.single r jk u) =
        f (lp.single r jk u) := fun jk u ↦ by
      rw [hP_eval]
      change (lp.dualEquiv ℝ (dyadicInterval jk.1 jk.2) p.conjExponent p hp) (a_jk jk) u = _
      dsimp only [a_jk]
      rw [(lp.dualEquiv ℝ (dyadicInterval jk.1 jk.2) p.conjExponent p hp).apply_symm_apply]
      rfl
    have hhas : HasSum (fun jk ↦ P ⟨a_jk, ha_mem⟩ (lp.single r jk (x jk)))
        (P ⟨a_jk, ha_mem⟩ x) :=
      (lp.hasSum_single hr x).map (P ⟨a_jk, ha_mem⟩) (P ⟨a_jk, ha_mem⟩).continuous
    have hhas' : HasSum (fun jk ↦ f (lp.single r jk (x jk))) (f x) :=
      (lp.hasSum_single hr x).map f f.continuous
    refine (hhas.congr_fun fun jk ↦ (hagree jk (x jk)).symm).unique hhas'
  intro Φ
  have hP'_surj : Function.Surjective P' := by
    intro g
    let b_jk : ∀ jk : ℕ × ℤ, E jk := fun jk ↦
      (lp.dualEquiv ℝ (dyadicInterval jk.1 jk.2) p p.conjExponent hp').symm
        (g.comp (lp.singleContinuousLinearMap ℝ E' r.conjExponent jk))
    have hb_mem : Memℓp b_jk r := by
      have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans hr₁).ne' hr
      have hr'₁ : 1 < r.conjExponent :=
        (ENNReal.HolderConjugate.lt_top_iff_one_lt r r.conjExponent).1 hr.lt_top
      have hfin : ∀ s : Finset (ℕ × ℤ), ∑ jk ∈ s, ‖b_jk jk‖ ^ r.toReal ≤ ‖g‖ ^ r.toReal := by
        intro s
        let α : ℕ × ℤ → ℝ := fun jk ↦ ‖b_jk jk‖
        have htest_s :
            ∀ γ : ℕ × ℤ →₀ ℝ,
              |∑ jk ∈ γ.support, α jk * γ jk| ≤
                ‖g‖ * ‖(⟨⇑γ, memℓp_finsupp γ⟩ : lp (fun _ : ℕ × ℤ ↦ ℝ) r.conjExponent)‖ := by
          intro γ
          have hextr : ∀ jk : ℕ × ℤ, ∃ v : E' jk, ‖v‖ ≤ 1 ∧
              g (lp.single r.conjExponent jk v) = ‖b_jk jk‖ := by
            intro jk
            by_cases hb0 : ‖b_jk jk‖ = 0
            · refine ⟨0, by simp, ?_⟩
              simp [hb0]
            · let b₀ : E jk := b_jk jk
              have hb₀_pos : 0 < ‖b₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hb0)
              have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp₁).ne' hp
              have hp'_pos : 0 < p.conjExponent.toReal :=
                ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero _ p) hp'
              have hconj_p : p.toReal.HolderConjugate p.conjExponent.toReal :=
                ENNReal.HolderConjugate.toReal_of_ne_top hp hp'
              let vfun : dyadicInterval jk.1 jk.2 → ℝ := fun l ↦
                (if 0 ≤ b₀ l then (1 : ℝ) else -1) *
                  (|b₀ l| ^ (p.toReal - 1)) * ‖b₀‖ ^ (1 - p.toReal)
              let v : E' jk := ⟨vfun, Memℓp.all _⟩
              have hv_norm : ‖v‖ = 1 := by
                have hsum_b : ∑ l : dyadicInterval jk.1 jk.2, |b₀ l| ^ p.toReal =
                    ‖b₀‖ ^ p.toReal := by
                  rw [lp.norm_rpow_eq_tsum hp_pos, tsum_fintype]
                  exact Finset.sum_congr rfl fun l _ ↦ by simp [Real.norm_eq_abs]
                rw [← Real.rpow_left_inj (norm_nonneg v) zero_le_one hp'_pos.ne']
                rw [lp.norm_rpow_eq_tsum hp'_pos, tsum_fintype, Real.one_rpow]
                have hterm : ∀ l : dyadicInterval jk.1 jk.2,
                    ‖v l‖ ^ p.conjExponent.toReal =
                      (|b₀ l| ^ p.toReal) * (‖b₀‖ ^ ((1 - p.toReal) * p.conjExponent.toReal)) := by
                  intro l
                  change |vfun l| ^ p.conjExponent.toReal = _
                  dsimp only [vfun]
                  have hs_abs : |(if 0 ≤ b₀ l then (1 : ℝ) else -1)| = 1 := by
                    split_ifs <;> norm_num
                  have hnn₁ : 0 ≤ |b₀ l| ^ (p.toReal - 1) := Real.rpow_nonneg (abs_nonneg _) _
                  have hnn₂ : 0 ≤ ‖b₀‖ ^ (1 - p.toReal) := Real.rpow_nonneg (norm_nonneg _) _
                  rw [abs_mul, abs_mul, hs_abs, one_mul,
                    abs_of_nonneg hnn₁, abs_of_nonneg hnn₂,
                    Real.mul_rpow hnn₁ hnn₂,
                    ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (norm_nonneg _),
                    hconj_p.sub_one_mul_conj]
                simp_rw [hterm, ← Finset.sum_mul, hsum_b, ← Real.rpow_add hb₀_pos]
                have hexp0 : p.toReal + (1 - p.toReal) * p.conjExponent.toReal = 0 := by
                  have := hconj_p.sub_one_mul_conj
                  linarith
                rw [hexp0, Real.rpow_zero]
              have hv_pair : (lp.dualEquiv ℝ (dyadicInterval jk.1 jk.2) p p.conjExponent hp') b₀ v =
                  ‖b₀‖ := by
                rw [lp.dualEquiv_apply, tsum_fintype]
                have hterm : ∀ l : dyadicInterval jk.1 jk.2,
                    b₀ l * v l = (|b₀ l| ^ p.toReal) * ‖b₀‖ ^ (1 - p.toReal) := by
                  intro l
                  change b₀ l * vfun l = _
                  dsimp only [vfun]
                  have hsign : b₀ l * (if 0 ≤ b₀ l then (1 : ℝ) else -1) = |b₀ l| := by
                    split_ifs with h0
                    · rw [mul_one, abs_of_nonneg h0]
                    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h0)]
                  calc b₀ l * ((if 0 ≤ b₀ l then (1 : ℝ) else -1) *
                          |b₀ l| ^ (p.toReal - 1) * ‖b₀‖ ^ (1 - p.toReal))
                      = ((b₀ l * (if 0 ≤ b₀ l then (1 : ℝ) else -1)) *
                          |b₀ l| ^ (p.toReal - 1)) * ‖b₀‖ ^ (1 - p.toReal) := by ring
                    _ = (|b₀ l| * |b₀ l| ^ (p.toReal - 1)) * ‖b₀‖ ^ (1 - p.toReal) := by rw [hsign]
                    _ = (|b₀ l| ^ p.toReal) * ‖b₀‖ ^ (1 - p.toReal) := by
                          congr 1
                          by_cases h0 : |b₀ l| = 0
                          · simp [h0, Real.zero_rpow hp_pos.ne',
                              Real.zero_rpow (sub_pos.mpr hconj_p.lt).ne']
                          · have hpos : 0 < |b₀ l| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
                            conv_lhs => lhs; rw [← Real.rpow_one |b₀ l|]
                            rw [← Real.rpow_add hpos, add_sub_cancel]
                simp_rw [hterm, ← Finset.sum_mul]
                have hsum_b : ∑ l : dyadicInterval jk.1 jk.2, |b₀ l| ^ p.toReal =
                    ‖b₀‖ ^ p.toReal := by
                  rw [lp.norm_rpow_eq_tsum hp_pos, tsum_fintype]
                  exact Finset.sum_congr rfl fun l _ ↦ by simp [Real.norm_eq_abs]
                rw [hsum_b, ← Real.rpow_add hb₀_pos, add_sub_cancel, Real.rpow_one]
              refine ⟨v, hv_norm.le, ?_⟩
              have hcomp : g (lp.single r.conjExponent jk v) =
                  (g.comp (lp.singleContinuousLinearMap ℝ E' r.conjExponent jk)) v := rfl
              let Edual' := lp.dualEquiv ℝ (dyadicInterval jk.1 jk.2) p p.conjExponent hp'
              rw [hcomp, ← Edual'.apply_symm_apply
                (g.comp (lp.singleContinuousLinearMap ℝ E' r.conjExponent jk))]
              exact hv_pair
          choose v hv_norm hv_eval using hextr
          let w : lp E' r.conjExponent :=
            ∑ jk ∈ γ.support, γ jk • lp.single r.conjExponent jk (v jk)
          have hsum_w : ∑ jk ∈ γ.support, α jk * γ jk = g w := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun jk _ ↦ ?_
            rw [map_smul, smul_eq_mul, hv_eval jk, mul_comm]
          have hw_norm : ‖w‖ ≤
              ‖(⟨⇑γ, memℓp_finsupp γ⟩ : lp (fun _ : ℕ × ℤ ↦ ℝ) r.conjExponent)‖ := by
            have hr'_pos : 0 < r.conjExponent.toReal :=
              ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero _ r) hr'
            refine lp.norm_le_of_forall_sum_le hr'_pos (norm_nonneg _) fun t ↦ ?_
            have hterm : ∀ jk : ℕ × ℤ,
                ‖w jk‖ ^ r.conjExponent.toReal ≤ |γ jk| ^ r.conjExponent.toReal :=
              fun jk ↦ by
                have hwjk : w jk = if jk ∈ γ.support then γ jk • v jk else 0 := by
                  have hsum_fn :
                      (∑ jk' ∈ γ.support, γ jk' • lp.single r.conjExponent jk' (v jk')) jk =
                        ∑ jk' ∈ γ.support, (γ jk' • lp.single r.conjExponent jk' (v jk')) jk := by
                    rw [lp.coeFn_sum, Finset.sum_apply]
                  change (∑ jk' ∈ γ.support, γ jk' • lp.single r.conjExponent jk' (v jk')) jk = _
                  rw [hsum_fn]
                  by_cases hjk : jk ∈ γ.support
                  · rw [ite_eq_left hjk, Finset.sum_eq_single jk]
                    · simp
                    · intro jk' _ hne
                      change γ jk' • lp.single r.conjExponent jk' (v jk') jk = 0
                      rw [lp.single_apply_ne _ _ _ (Ne.symm hne), smul_zero]
                    · intro hnot; exact False.elim (hnot hjk)
                  · rw [ite_eq_right hjk, Finset.sum_eq_zero]
                    intro jk' hjk'
                    have hne : jk ≠ jk' := fun h ↦ hjk (h ▸ hjk')
                    change γ jk' • lp.single r.conjExponent jk' (v jk') jk = 0
                    rw [lp.single_apply_ne _ _ _ hne, smul_zero]
                rw [hwjk]
                split_ifs
                · rw [norm_smul, Real.norm_eq_abs]
                  refine Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) (norm_nonneg _)) ?_ hr'_pos.le
                  exact mul_le_of_le_one_right (abs_nonneg _) (hv_norm jk)
                · rw [norm_zero, Real.zero_rpow hr'_pos.ne']
                  exact Real.rpow_nonneg (abs_nonneg _) _
            let γlp : lp (fun _ : ℕ × ℤ ↦ ℝ) r.conjExponent := ⟨⇑γ, memℓp_finsupp γ⟩
            calc ∑ jk ∈ t, ‖w jk‖ ^ r.conjExponent.toReal
                ≤ ∑ jk ∈ t, |γ jk| ^ r.conjExponent.toReal := Finset.sum_le_sum fun jk _ ↦ hterm jk
              _ = ∑ jk ∈ t, ‖γlp jk‖ ^ r.conjExponent.toReal :=
                    Finset.sum_congr rfl fun jk _ ↦ by simp [γlp, Real.norm_eq_abs]
              _ ≤ ‖γlp‖ ^ r.conjExponent.toReal := lp.sum_rpow_le_norm_rpow hr'_pos γlp t
          rw [hsum_w]
          have hgw : |g w| ≤ ‖g‖ * ‖w‖ := by
            simpa only [Real.norm_eq_abs] using g.le_opNorm w
          exact hgw.trans (mul_le_mul_of_nonneg_left hw_norm (norm_nonneg g))
        obtain ⟨hα, hα_norm⟩ := memℓp_conj_of_forall_finsupp_sum_le
          (r' := r) hr'₁ α (norm_nonneg g) htest_s
        have hs_le := lp.sum_rpow_le_norm_rpow hr_pos ⟨α, hα⟩ s
        have hnorm_pow : ‖(⟨α, hα⟩ : lp (fun _ : ℕ × ℤ ↦ ℝ) r)‖ ^ r.toReal ≤ ‖g‖ ^ r.toReal :=
          Real.rpow_le_rpow (norm_nonneg _) hα_norm hr_pos.le
        have hsum_eq :
            ∑ jk ∈ s, ‖b_jk jk‖ ^ r.toReal =
              ∑ jk ∈ s, ‖(⟨α, hα⟩ : lp (fun _ : ℕ × ℤ ↦ ℝ) r) jk‖ ^ r.toReal :=
          Finset.sum_congr rfl fun jk _ ↦ by
            simp only [α, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        rw [hsum_eq]
        exact hs_le.trans hnorm_pow
      exact memℓp_gen' hfin
    refine ⟨⟨b_jk, hb_mem⟩, ContinuousLinearMap.ext fun y ↦ ?_⟩
    have hagree : ∀ (jk : ℕ × ℤ) (v : E' jk), P' ⟨b_jk, hb_mem⟩ (lp.single r.conjExponent jk v) =
        g (lp.single r.conjExponent jk v) := fun jk v ↦ by
      rw [hP'_eval]
      change (lp.dualEquiv ℝ (dyadicInterval jk.1 jk.2) p p.conjExponent hp') (b_jk jk) v = _
      dsimp only [b_jk]
      rw [(lp.dualEquiv ℝ (dyadicInterval jk.1 jk.2) p p.conjExponent hp').apply_symm_apply]
      rfl
    have hhas : HasSum (fun jk ↦ P' ⟨b_jk, hb_mem⟩ (lp.single r.conjExponent jk (y jk)))
        (P' ⟨b_jk, hb_mem⟩ y) :=
      (lp.hasSum_single hr' y).map (P' ⟨b_jk, hb_mem⟩) (P' ⟨b_jk, hb_mem⟩).continuous
    have hhas' : HasSum (fun jk ↦ g (lp.single r.conjExponent jk (y jk))) (g y) :=
      (lp.hasSum_single hr' y).map g g.continuous
    refine (hhas.congr_fun fun jk ↦ (hagree jk (y jk)).symm).unique hhas'
  obtain ⟨b, hb⟩ := hP'_surj (Φ.comp P)
  refine ⟨b, ContinuousLinearMap.ext fun f ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hP_surj f
  have hΦ : Φ (P a) = P' b a := by
    have := DFunLike.congr_fun hb a
    simpa [ContinuousLinearMap.comp_apply] using this.symm
  rw [NormedSpace.dual_def, hΦ]
  simp only [P, P', lp.dualPairing_apply]
  refine tsum_congr fun jk ↦ ?_
  change (lp.dualEquiv ℝ (dyadicInterval jk.1 jk.2) p.conjExponent p hp) (a jk) (b jk) =
    (lp.dualEquiv ℝ (dyadicInterval jk.1 jk.2) p p.conjExponent hp') (b jk) (a jk)
  simp only [lp.dualEquiv_apply, mul_comm]

/-- **Proposition 6.6** (Reflexivity of $\ell^p_{q, r}$ / `\label{prop:reflexivity-lpqr}`):
for $1 < p < \infty$ and $1 < r < \infty$, the discrete Bourgain–Morrey sequence space
$\ell^p_{q, r}(\mathbb{Z})$ is reflexive. -/
theorem BourgainMorreySeq.surjective_inclusionInDoubleDual
    (hp₁ : 1 < p) (hp : p ≠ ∞) (hr₁ : 1 < r) (hr : r ≠ ∞) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (BourgainMorreySeq p q r)) := by
  let J := BourgainMorreySeq.toDyadicLp (p := p) (q := q) (r := r)
  have hclosed : IsClosed (Set.range J) := BourgainMorreySeq.isClosed_range_toDyadicLp
  let e : BourgainMorreySeq p q r ≃L[ℝ] LinearMap.range J.toLinearMap :=
    J.equivRange.toContinuousLinearEquiv
  have hsub_refl : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (LinearMap.range J.toLinearMap)) :=
    Submodule.surjective_inclusionInDoubleDual _ hclosed
      (lp_pi_lp_surjective_inclusionInDoubleDual hp₁ hp hr₁ hr)
  exact (ContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff e).mpr hsub_refl

/-- Reflexivity of the block space $\mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$ for
$1 < p < q < \infty$ and $1 < r < \infty$. -/
theorem BlockSpace.surjective_inclusionInDoubleDual {p' q' r' : ℝ≥0∞}
    [Fact (1 ≤ p')] [Fact (1 ≤ q')] [Fact (q' < p')] [Fact (1 ≤ r')]
    [p.HolderConjugate p'] [q.HolderConjugate q'] [r.HolderConjugate r']
    (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞) (hr₁ : 1 < r) (hr : r ≠ ∞) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (BlockSpace p' q' r')) := by
  have hp : p ≠ ∞ := (hpq.trans hq.lt_top).ne
  have h_bm : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (BourgainMorreySeq p q r)) :=
    BourgainMorreySeq.surjective_inclusionInDoubleDual hp₁ hp hr₁ hr
  let E := predualEquiv (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
    hpq hp₁ hq hr₁ hr
  have h_dual : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ (BlockSpace p' q' r'))) :=
    (ContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff E.toContinuousLinearEquiv).mp h_bm
  exact TauCeti.surjective_inclusionInDoubleDual_of_strongDual h_dual

/-- **Theorem 6.7** (Duality / `\label{thm:duality}`):
for $1 < p < q < \infty$ and $1 < r < \infty$ with Hölder conjugates $p', q', r'$,
$(\ell^p_{q, r}(\mathbb{Z}))^*$ is linearly isometrically isomorphic to
$\mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$ via the canonical pairing
$\langle x, y \rangle = \sum_{n \in \mathbb{Z}} x(n) y(n)$. -/
def dualEquivBlockSpace {p' q' r' : ℝ≥0∞}
    [Fact (1 ≤ p')] [Fact (1 ≤ q')] [Fact (q' < p')] [Fact (1 ≤ r')]
    [p.HolderConjugate p'] [q.HolderConjugate q'] [r.HolderConjugate r']
    (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞) (hr₁ : 1 < r) (hr : r ≠ ∞) :
    BlockSpace p' q' r' ≃ₗᵢ[ℝ] StrongDual ℝ (BourgainMorreySeq p q r) := by
  let E := predualEquiv (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
    hpq hp₁ hq hr₁ hr
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (BlockSpace p' q' r')) :=
    BlockSpace.surjective_inclusionInDoubleDual hpq hp₁ hq hr₁ hr
  let adj : StrongDual ℝ (StrongDual ℝ (BlockSpace p' q' r')) ≃ₗᵢ[ℝ]
      StrongDual ℝ (BourgainMorreySeq p q r) :=
    { toFun := ContinuousLinearMap.precomp ℝ E.toContinuousLinearEquiv.toContinuousLinearMap
      map_add' := fun Φ Ψ ↦ by ext x; simp
      map_smul' := fun c Φ ↦ by ext x; simp
      invFun := ContinuousLinearMap.precomp ℝ E.symm.toContinuousLinearEquiv.toContinuousLinearMap
      left_inv := fun Φ ↦ by ext x; simp
      right_inv := fun f ↦ by ext x; simp
      norm_map' := fun Φ ↦ by
        refine le_antisymm ?_ ?_
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ) fun x ↦ ?_
          simpa using Φ.le_opNorm (E x)
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_
          have h := (ContinuousLinearMap.precomp ℝ
            E.toContinuousLinearEquiv.toContinuousLinearMap Φ).le_opNorm (E.symm g)
          simpa using h }
  let J : BlockSpace p' q' r' ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ (BlockSpace p' q' r')) :=
    LinearIsometryEquiv.ofSurjective
      (NormedSpace.inclusionInDoubleDualLi ℝ (E := BlockSpace p' q' r')) hrefl
  exact J.trans adj

/-- Formula for `dualEquivBlockSpace`: evaluating the functional corresponding to
$y \in \mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$ on $x \in \ell^p_{q, r}(\mathbb{Z})$ gives
$\sum_{n \in \mathbb{Z}} x(n) y(n)$. -/
@[simp, grind =]
theorem dualEquivBlockSpace_apply {p' q' r' : ℝ≥0∞}
    [Fact (1 ≤ p')] [Fact (1 ≤ q')] [Fact (q' < p')] [Fact (1 ≤ r')]
    [p.HolderConjugate p'] [q.HolderConjugate q'] [r.HolderConjugate r']
    (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞) (hr₁ : 1 < r) (hr : r ≠ ∞)
    (y : BlockSpace p' q' r') (x : BourgainMorreySeq p q r) :
    dualEquivBlockSpace (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
        hpq hp₁ hq hr₁ hr y x = ∑' n : ℤ, x n * y n := by
  let E := predualEquiv (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
    hpq hp₁ hq hr₁ hr
  change (NormedSpace.inclusionInDoubleDual ℝ (BlockSpace p' q' r') y) (E x) = _
  rw [NormedSpace.dual_def]
  exact predualEquiv_apply hpq hp₁ hq hr₁ hr x y

/-- The representing sequence $y = (\mathrm{dualEquivBlockSpace})^{-1} f$ has entries
$y(n) = f(e^n)$. -/
@[simp, grind =]
theorem dualEquivBlockSpace_symm_apply {p' q' r' : ℝ≥0∞}
    [Fact (1 ≤ p')] [Fact (1 ≤ q')] [Fact (q' < p')] [Fact (1 ≤ r')]
    [p.HolderConjugate p'] [q.HolderConjugate q'] [r.HolderConjugate r']
    (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞) (hr₁ : 1 < r) (hr : r ≠ ∞)
    (f : StrongDual ℝ (BourgainMorreySeq p q r)) (n : ℤ) :
    ((dualEquivBlockSpace (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
        hpq hp₁ hq hr₁ hr).symm f) n =
      f (BourgainMorreySeq.unitVec hpq n) := by
  have h := congrArg (fun g : StrongDual ℝ (BourgainMorreySeq p q r) ↦
      g (BourgainMorreySeq.unitVec hpq n))
    ((dualEquivBlockSpace (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
      hpq hp₁ hq hr₁ hr).apply_symm_apply f)
  rw [dualEquivBlockSpace_apply] at h
  have htsum :
      (∑' m : ℤ, (BourgainMorreySeq.unitVec (p := p) (q := q) (r := r) hpq n) m *
          ((dualEquivBlockSpace (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
            hpq hp₁ hq hr₁ hr).symm f) m) =
        ((dualEquivBlockSpace (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
          hpq hp₁ hq hr₁ hr).symm f) n := by
    have hterm : ∀ m : ℤ, (BourgainMorreySeq.unitVec (p := p) (q := q) (r := r) hpq n) m *
          ((dualEquivBlockSpace (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
            hpq hp₁ hq hr₁ hr).symm f) m =
          if m = n then ((dualEquivBlockSpace (p := p) (q := q) (r := r) (p' := p') (q' := q')
            (r' := r') hpq hp₁ hq hr₁ hr).symm f) n else 0 := fun m ↦ by
      rw [BourgainMorreySeq.unitVec_apply]
      split_ifs with hm
      · subst hm; rw [one_mul]
      · rw [zero_mul]
    simp only [hterm, tsum_ite_eq]
  exact htsum.symm.trans h

/-- **Theorem 2.4** (`\label{thm:duality-main}`):
for $1 < p < q < \infty$ and $1 < r < \infty$, $(\ell^p_{q, r}(\mathbb{Z}))^*$ is linearly
isometrically isomorphic to the block space $\mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$, with both
$\ell^p_{q, r}(\mathbb{Z})$ and $\mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$ reflexive. -/
theorem duality_main {p' q' r' : ℝ≥0∞}
    [Fact (1 ≤ p')] [Fact (1 ≤ q')] [Fact (q' < p')] [Fact (1 ≤ r')]
    [p.HolderConjugate p'] [q.HolderConjugate q'] [r.HolderConjugate r']
    (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞) (hr₁ : 1 < r) (hr : r ≠ ∞) :
    Nonempty (BlockSpace p' q' r' ≃ₗᵢ[ℝ] StrongDual ℝ (BourgainMorreySeq p q r)) ∧
      Nonempty (BourgainMorreySeq p q r ≃ₗᵢ[ℝ] StrongDual ℝ (BlockSpace p' q' r')) ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (BourgainMorreySeq p q r)) ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (BlockSpace p' q' r')) :=
  ⟨⟨dualEquivBlockSpace hpq hp₁ hq hr₁ hr⟩,
    ⟨predualEquiv hpq hp₁ hq hr₁ hr⟩,
    BourgainMorreySeq.surjective_inclusionInDoubleDual hp₁ (hpq.trans hq.lt_top).ne hr₁ hr,
    BlockSpace.surjective_inclusionInDoubleDual hpq hp₁ hq hr₁ hr⟩

end ReflexivityAndDuality

end Papers.arxiv_2602_00322
