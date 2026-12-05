module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Chapman, Akshat Mudgal, "Counting
   solutions to the quadratic determinant equation", arXiv:2605.15434,
   https://arxiv.org/abs/2605.15434. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15434.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import PaperLib.NumberTheory.SelbergDelange.Cofactor

/-!
# Local p-Adic Solution Counts and the Singular Series Euler Product

This module evaluates the local $p$-adic solution counts $N_{p,k}(m)$ for the congruence
$x_1 x_2 + x_3 x_4 \equiv m \pmod{p^k}$, computes the limiting local $p$-adic densities
$\sigma_p(m)$, and establishes the convergent Euler product formula
$\mathfrak{S}_h = \zeta(2)^{-1} \sum_{d \mid h} d^{-1}$ for Chapman and Mudgal's paper *Counting
solutions to the quadratic determinant equation* (`arXiv:2605.15434v1`), under standard Lean axioms.

## Main declarations

- `pAdicSolCount_eq`: exact evaluation of $N_{p,k}(m)$ for prime $p$, nonzero $m \in \mathbb{Z}$,
  and $k > 10 \nu_p(|m|)$.
- `tendsto_sigmaP`, `sigmaP_eq`, `tendsto_pAdicQuadDetCount`: convergence of $p^{-3k} N_{p,k}(m)$
  and $p^{-3k} M_{p,k}(m)$ as $k \to \infty$, and the closed form
  $\sigma_p(m) = (1 - p^{-2}) \sum_{j = 0}^{\nu_p(|m|)} p^{-j}$.
- `hasProd_singularSeries`, `singularSeries_eq`, `hasProd_singularSeries_self`: unconditional
  convergence and closed-form evaluation
  $\mathfrak{S}_h = \prod_p \sigma_p(h) = (\mathrm{Re}\,\zeta(2))^{-1} \sum_{d \mid h} d^{-1}$ for
  $h \ge 1$.

## Source correspondence

Corresponds to `QuadraticDeterminantPaper_arXiv.tex`
(`arXiv:2605.15434v1`):

- Section 1 (`\ref{prop1.5}`, `\eqref{eqn1.4}`): `singularSeries_eq`,
  `hasProd_singularSeries_self`.
- Section 5.1 (`\ref{lem5.1}`, `\eqref{eqn5.1}`, `\eqref{eqn5.2}`): `pAdicSolCount_eq`,
  `tendsto_sigmaP`, `sigmaP_eq`, `tendsto_pAdicQuadDetCount`, `hasProd_singularSeries`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_15434

open Filter
open scoped Topology

/-! ### Section 5.1: p-Adic Solution Counts and Singular Series -/

section SingularSeries

private lemma card_zmod_dvd_val (p k j : ℕ) [NeZero (p ^ k)] (hp : p ≠ 0) (hjk : j ≤ k) :
    ((Finset.univ : Finset (ZMod (p ^ k))).filter (fun x ↦ p ^ j ∣ x.val)).card =
      p ^ (k - j) := by
  have hpj_pos : 0 < p ^ j := Nat.pos_of_ne_zero (pow_ne_zero j hp)
  have hpk_eq : p ^ k = p ^ j * p ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le hjk]
  rw [← Finset.card_range (p ^ (k - j))]
  refine Finset.card_bij (fun x _ ↦ x.val / p ^ j)
    (fun x _ ↦ Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt x) hpk_eq)))
    (fun x₁ hx₁ x₂ hx₂ hdiv ↦ by
      have hd₁ : p ^ j ∣ x₁.val := (Finset.mem_filter.mp hx₁).2
      have hd₂ : p ^ j ∣ x₂.val := (Finset.mem_filter.mp hx₂).2
      apply ZMod.val_injective
      rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, hdiv])
    (fun b hb ↦ ⟨((p ^ j * b : ℕ) : ZMod (p ^ k)), ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_eq
      (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hb) hpj_pos) hpk_eq.symm)]
    exact dvd_mul_right _ _
  · rw [ZMod.val_natCast_of_lt (lt_of_lt_of_eq
      (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hb) hpj_pos) hpk_eq.symm)]
    exact Nat.mul_div_right b hpj_pos

private lemma card_zmod_linear_fiber {p k i : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hik : i ≤ k)
    {a c₀ : ZMod (p ^ k)} (ha1 : p ^ i ∣ a.val) (ha2 : ¬ p ^ (i + 1) ∣ a.val) :
    ((Finset.univ : Finset (ZMod (p ^ k))).filter
      (fun x ↦ a * x = ((p ^ i : ℕ) : ZMod (p ^ k)) * c₀)).card = p ^ i := by
  set u : ℕ := a.val / p ^ i
  have ha_eq : a = ((p ^ i : ℕ) : ZMod (p ^ k)) * (u : ZMod (p ^ k)) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' ha1, ZMod.natCast_zmod_val]
  have hu_ndvd : ¬ p ∣ u := fun hpu ↦ ha2 (by
    rw [← Nat.mul_div_cancel' ha1, pow_succ]; exact mul_dvd_mul_left (p ^ i) hpu)
  obtain ⟨u₀, hu₀⟩ := (ZMod.isUnit_iff_coprime u (p ^ k)).mpr
    ((hp.coprime_iff_not_dvd.mpr hu_ndvd).symm.pow_right k)
  have hpki : p ^ k = p ^ i * p ^ (k - i) := by rw [← pow_add, Nat.add_sub_of_le hik]
  have hpi_pos : 0 < p ^ i := Nat.pos_of_ne_zero (pow_ne_zero i hp.ne_zero)
  have hinv_cancel : ∀ z : ZMod (p ^ k),
      ((u₀⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * ((u₀ : ZMod (p ^ k)) * z) = z := fun z ↦ by
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hcongr : ((Finset.univ : Finset (ZMod (p ^ k))).filter
      (fun x ↦ a * x = ((p ^ i : ℕ) : ZMod (p ^ k)) * c₀)).card =
      ((Finset.univ : Finset (ZMod (p ^ k))).filter (fun w ↦ p ^ (k - i) ∣ w.val)).card := by
    refine Finset.card_bij (fun x _ ↦ (u₀ : ZMod (p ^ k)) * x - c₀)
      (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_) (fun w hw ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hmul : ((p ^ i : ℕ) : ZMod (p ^ k)) * ((u₀ : ZMod (p ^ k)) * x - c₀) = 0 := by
        calc ((p ^ i : ℕ) : ZMod (p ^ k)) * ((u₀ : ZMod (p ^ k)) * x - c₀)
            = a * x - ((p ^ i : ℕ) : ZMod (p ^ k)) * c₀ := by rw [ha_eq, ← hu₀]; ring
          _ = 0 := sub_eq_zero.mpr hx
      have hcast : p ^ k ∣ p ^ i * ((u₀ : ZMod (p ^ k)) * x - c₀).val :=
        (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_mul, ZMod.natCast_zmod_val, hmul])
      exact (Nat.mul_dvd_mul_iff_left hpi_pos).mp (dvd_trans (dvd_of_eq hpki.symm) hcast)
    · rw [← hinv_cancel x₁, ← hinv_cancel x₂, sub_left_inj.mp h]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      refine ⟨((u₀⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * (w + c₀), ?_, by
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
          add_sub_cancel_right]⟩
      have hmul : ((p ^ i : ℕ) : ZMod (p ^ k)) * w = 0 := by
        have h1 : ((p ^ i * w.val : ℕ) : ZMod (p ^ k)) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr
            (dvd_trans (dvd_of_eq hpki) (mul_dvd_mul_left (p ^ i) hw))
        rwa [Nat.cast_mul, ZMod.natCast_zmod_val] at h1
      rw [ha_eq, ← hu₀]
      calc ((p ^ i : ℕ) : ZMod (p ^ k)) * (u₀ : ZMod (p ^ k)) *
              (((u₀⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * (w + c₀))
          = ((p ^ i : ℕ) : ZMod (p ^ k)) *
              (((u₀ : ZMod (p ^ k)) * ((u₀⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) * (w + c₀)) := by
            ring
        _ = ((p ^ i : ℕ) : ZMod (p ^ k)) * w + ((p ^ i : ℕ) : ZMod (p ^ k)) * c₀ := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]; ring
        _ = ((p ^ i : ℕ) : ZMod (p ^ k)) * c₀ := by rw [hmul, zero_add]
  rw [hcongr, card_zmod_dvd_val p k (k - i) hp.ne_zero (Nat.sub_le k i), Nat.sub_sub_self hik]

private lemma card_zmod_pair_fiber_left {p k i : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hik : i ≤ k)
    {m : ℤ} (hm : (p ^ i : ℤ) ∣ m) {x₁ x₃ : ZMod (p ^ k)}
    (hx₁ : p ^ i ∣ x₁.val) (hx₃ : p ^ i ∣ x₃.val) (h1 : ¬ p ^ (i + 1) ∣ x₁.val) :
    ((Finset.univ : Finset (ZMod (p ^ k) × ZMod (p ^ k))).filter
      (fun y ↦ x₁ * y.1 + x₃ * y.2 = (m : ZMod (p ^ k)))).card = p ^ (k + i) := by
  obtain ⟨m₀, hm₀⟩ := hm
  have hm_cast : (m : ZMod (p ^ k)) = ((p ^ i : ℕ) : ZMod (p ^ k)) * (m₀ : ZMod (p ^ k)) := by
    rw [hm₀, Int.cast_mul]; congr 1; simp
  have hx₃_eq : x₃ = ((p ^ i : ℕ) : ZMod (p ^ k)) * ((x₃.val / p ^ i : ℕ) : ZMod (p ^ k)) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hx₃, ZMod.natCast_zmod_val]
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product_right]
  have hconst : ∀ y₂ : ZMod (p ^ k), (∑ y₁ : ZMod (p ^ k),
      if x₁ * y₁ + x₃ * y₂ = (m : ZMod (p ^ k)) then 1 else 0) = p ^ i := fun y₂ ↦ by
    rw [← Finset.card_filter]
    have hcongr : Finset.univ.filter (fun y₁ : ZMod (p ^ k) ↦
          x₁ * y₁ + x₃ * y₂ = (m : ZMod (p ^ k))) =
        Finset.univ.filter (fun y₁ : ZMod (p ^ k) ↦ x₁ * y₁ = ((p ^ i : ℕ) : ZMod (p ^ k)) *
          ((m₀ : ZMod (p ^ k)) - ((x₃.val / p ^ i : ℕ) : ZMod (p ^ k)) * y₂)) := by
      ext y₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hm_cast]; conv_lhs => rw [hx₃_eq]
      exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    rw [hcongr]; exact card_zmod_linear_fiber hp hik hx₁ h1
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, ZMod.card (p ^ k), smul_eq_mul, pow_add]

private lemma card_zmod_pair_fiber {p k i : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hik : i ≤ k)
    {m : ℤ} (hm : (p ^ i : ℤ) ∣ m) {x₁ x₃ : ZMod (p ^ k)}
    (hx₁ : p ^ i ∣ x₁.val) (hx₃ : p ^ i ∣ x₃.val)
    (hnot : ¬ (p ^ (i + 1) ∣ x₁.val ∧ p ^ (i + 1) ∣ x₃.val)) :
    ((Finset.univ : Finset (ZMod (p ^ k) × ZMod (p ^ k))).filter
      (fun y ↦ x₁ * y.1 + x₃ * y.2 = (m : ZMod (p ^ k)))).card = p ^ (k + i) := by
  by_cases h1 : p ^ (i + 1) ∣ x₁.val
  · have hswap : ((Finset.univ : Finset (ZMod (p ^ k) × ZMod (p ^ k))).filter
        (fun y ↦ x₁ * y.1 + x₃ * y.2 = (m : ZMod (p ^ k)))).card =
        ((Finset.univ : Finset (ZMod (p ^ k) × ZMod (p ^ k))).filter
          (fun y ↦ x₃ * y.1 + x₁ * y.2 = (m : ZMod (p ^ k)))).card :=
      Finset.card_bij (fun y _ ↦ (y.2, y.1))
        (fun y hy ↦ by simp_all [add_comm])
        (fun _ _ _ _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
        (fun y hy ↦ ⟨(y.2, y.1), by simp_all [add_comm], rfl⟩)
    rw [hswap]; exact card_zmod_pair_fiber_left hp hik hm hx₃ hx₁ (fun h ↦ hnot ⟨h1, h⟩)
  · exact card_zmod_pair_fiber_left hp hik hm hx₁ hx₃ h1

/-- For every prime $p$, nonzero integer $m$, and exponent $k > 10 \nu_p(|m|)$, the number of
solutions in $(\mathbb{Z}/p^k\mathbb{Z})^4$ to $x_1 x_2 + x_3 x_4 \equiv m \pmod{p^k}$ equals
$p^{3k} (1 - p^{-2}) \sum_{j = 0}^{\nu_p(|m|)} p^{-j}$. -/
theorem pAdicSolCount_eq {p k : ℕ} (hp : p.Prime) {m : ℤ} (hm : m ≠ 0)
    (hk : 10 * padicValNat p m.natAbs < k) :
    (pAdicSolCount p k m : ℝ) =
      (p : ℝ) ^ (3 * k) * (1 - 1 / (p : ℝ) ^ 2) *
        ∑ j ∈ Finset.range (padicValNat p m.natAbs + 1), 1 / (p : ℝ) ^ j := by
  classical
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have := Fact.mk hp
  have hv_eq : padicValNat p m.natAbs = multiplicity p m.natAbs := Nat.padicValNat_def
  set v : ℕ := padicValNat p m.natAbs
  have hvk : v + 1 ≤ k := by omega
  have hdv : p ^ v ∣ m.natAbs := hv_eq ▸ pow_multiplicity_dvd p m.natAbs
  have hndv : ¬ p ^ (v + 1) ∣ m.natAbs :=
    hv_eq ▸ pow_succ_multiplicity_not_dvd (Int.natAbs_ne_zero.mpr hm)
  let P : ℕ → ZMod (p ^ k) × ZMod (p ^ k) → Prop := fun j z ↦ p ^ j ∣ z.1.val ∧ p ^ j ∣ z.2.val
  let B : ℕ → Finset (ZMod (p ^ k) × ZMod (p ^ k)) :=
    fun i ↦ Finset.univ.filter (fun z ↦ P i z ∧ ¬ P (i + 1) z)
  have hB_card : ∀ i ∈ Finset.range (v + 1),
      (B i).card = p ^ (2 * k - 2 * i) - p ^ (2 * k - 2 * i - 2) := fun i hi ↦ by
    have hik : i + 1 ≤ k := by rw [Finset.mem_range] at hi; omega
    have hsub : Finset.univ.filter (P (i + 1)) ⊆ Finset.univ.filter (P i) := fun z hz ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hz ⊢
      exact ⟨dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ i)) hz.1,
        dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ i)) hz.2⟩
    have hA_card : ∀ j ≤ k, (Finset.univ.filter (P j)).card = p ^ (2 * k - 2 * j) := fun j hjk ↦ by
      have hprod : Finset.univ.filter (P j) =
          Finset.univ.filter (fun x : ZMod (p ^ k) ↦ p ^ j ∣ x.val) ×ˢ
            Finset.univ.filter (fun x : ZMod (p ^ k) ↦ p ^ j ∣ x.val) := by ext z; simp [P]
      rw [hprod, Finset.card_product, card_zmod_dvd_val p k j hp.ne_zero hjk, ← pow_add,
        show (k - j) + (k - j) = 2 * k - 2 * j by omega]
    have hsdiff : B i = Finset.univ.filter (P i) \ Finset.univ.filter (P (i + 1)) := by
      ext z; simp only [B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hsdiff, Finset.card_sdiff_of_subset hsub, hA_card i (by omega), hA_card (i + 1) hik,
      show 2 * k - 2 * (i + 1) = 2 * k - 2 * i - 2 by omega]
  have hB_disj : Set.PairwiseDisjoint (↑(Finset.range (v + 1))) B := by
    intro i₁ hi₁ i₂ hi₂ hne
    rw [Finset.coe_range, Set.mem_Iio] at hi₁ hi₂; rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
    rcases lt_or_gt_of_ne hne with h | h
    · exact hz₁.2 ⟨dvd_trans (Nat.pow_dvd_pow p h) hz₂.1.1,
        dvd_trans (Nat.pow_dvd_pow p h) hz₂.1.2⟩
    · exact hz₂.2 ⟨dvd_trans (Nat.pow_dvd_pow p h) hz₁.1.1,
        dvd_trans (Nat.pow_dvd_pow p h) hz₁.1.2⟩
  have hB_union : (Finset.range (v + 1)).biUnion B =
      Finset.univ.filter (fun z : ZMod (p ^ k) × ZMod (p ^ k) ↦ ¬ P (v + 1) z) := by
    ext z
    simp only [B, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨fun ⟨i, hi, _, hnot⟩ hPv ↦ hnot ⟨dvd_trans (Nat.pow_dvd_pow p hi) hPv.1,
      dvd_trans (Nat.pow_dvd_pow p hi) hPv.2⟩, fun hnot ↦ ?_⟩
    obtain ⟨i, hiS, himax⟩ := Finset.exists_max_image
      ((Finset.range (v + 1)).filter (fun i ↦ P i z))
      id ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ v),
        ⟨one_dvd _, one_dvd _⟩⟩⟩
    rw [Finset.mem_filter, Finset.mem_range] at hiS
    refine ⟨i, hiS.1, hiS.2, fun hi1 ↦ ?_⟩
    have hi1_lt : i + 1 < v + 1 := by
      by_contra hge; exact hnot ((show i + 1 = v + 1 by omega) ▸ hi1)
    have hle := himax (i + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi1_lt, hi1⟩)
    dsimp only [id] at hle; omega
  have hsol_nat : pAdicSolCount p k m =
      ∑ i ∈ Finset.range (v + 1),
        (p ^ (2 * k - 2 * i) - p ^ (2 * k - 2 * i - 2)) * p ^ (k + i) := by
    rw [pAdicSolCount_eq_card]
    have hbij : ((Finset.univ :
        Finset (ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k))).filter
          (fun x ↦ x.1 * x.2.1 + x.2.2.1 * x.2.2.2 = (m : ZMod (p ^ k)))).card =
        ((Finset.univ : Finset ((ZMod (p ^ k) × ZMod (p ^ k)) ×
            (ZMod (p ^ k) × ZMod (p ^ k)))).filter
          (fun q ↦ q.1.1 * q.2.1 + q.1.2 * q.2.2 = (m : ZMod (p ^ k)))).card :=
      Finset.card_bij (fun x _ ↦ ((x.1, x.2.2.1), (x.2.1, x.2.2.2))) (fun x hx ↦ by simp_all)
        (fun ⟨a₁, a₂, a₃, a₄⟩ _ ⟨b₁, b₂, b₃, b₄⟩ _ h ↦ by simp_all)
        (fun ⟨⟨x₁, x₃⟩, ⟨x₂, x₄⟩⟩ hq ↦ ⟨(x₁, x₂, x₃, x₄), by simp_all, rfl⟩)
    rw [hbij, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    simp_rw [← Finset.card_filter]
    have hsplit_univ : ∑ z : ZMod (p ^ k) × ZMod (p ^ k),
        ((Finset.univ : Finset (ZMod (p ^ k) × ZMod (p ^ k))).filter
          (fun y ↦ z.1 * y.1 + z.2 * y.2 = (m : ZMod (p ^ k)))).card =
        ∑ z ∈ Finset.univ.filter (fun z : ZMod (p ^ k) × ZMod (p ^ k) ↦ ¬ P (v + 1) z),
          ((Finset.univ : Finset (ZMod (p ^ k) × ZMod (p ^ k))).filter
            (fun y ↦ z.1 * y.1 + z.2 * y.2 = (m : ZMod (p ^ k)))).card := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z ↦ ¬ P (v + 1) z)]
      have hzero : ∑ z ∈ Finset.univ.filter (fun z : ZMod (p ^ k) × ZMod (p ^ k) ↦ ¬ ¬ P (v + 1) z),
          ((Finset.univ : Finset (ZMod (p ^ k) × ZMod (p ^ k))).filter
            (fun y ↦ z.1 * y.1 + z.2 * y.2 = (m : ZMod (p ^ k)))).card = 0 := by
        refine Finset.sum_eq_zero fun z hz ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hz
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        obtain ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := hz
        have hz₁ : z.1 = (p : ZMod (p ^ k)) ^ (v + 1) * (q₁ : ZMod (p ^ k)) := by
          rw [← Nat.cast_pow, ← Nat.cast_mul, ← hq₁, ZMod.natCast_zmod_val]
        have hz₂ : z.2 = (p : ZMod (p ^ k)) ^ (v + 1) * (q₂ : ZMod (p ^ k)) := by
          rw [← Nat.cast_pow, ← Nat.cast_mul, ← hq₂, ZMod.natCast_zmod_val]
        have hcast : ((p ^ (v + 1) * (q₁ * y.1.val + q₂ * y.2.val) : ℕ) : ZMod (p ^ k)) =
            (m : ZMod (p ^ k)) := by
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← hy, hz₁, hz₂]
          ring
        rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub] at hcast
        exact hndv (Int.natCast_dvd.mp (by
          simpa [Int.natCast_mul] using dvd_add (dvd_mul_right ((p ^ (v + 1) : ℕ) : ℤ)
            ((q₁ * y.1.val + q₂ * y.2.val : ℕ) : ℤ))
            (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hvk)) hcast)))
      rw [hzero, add_zero]
    rw [hsplit_univ, ← hB_union, Finset.sum_biUnion hB_disj]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    have hdm : (p ^ i : ℤ) ∣ m := Int.natCast_dvd.mpr (dvd_trans (Nat.pow_dvd_pow p (by omega)) hdv)
    rw [Finset.sum_congr rfl (fun z hz ↦ by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact card_zmod_pair_fiber hp (by omega) hdm hz.1.1 hz.1.2 hz.2),
      Finset.sum_const, smul_eq_mul, hB_card i hi]
  rw [hsol_nat, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have he1 : 2 * k - 2 * i + (k + i) = 3 * k - i := by omega
  have he2 : 2 * k - 2 * i - 2 + (k + i) = 3 * k - i - 2 := by omega
  rw [Nat.cast_mul, Nat.cast_sub (Nat.pow_le_pow_right hp.pos (by omega)),
    Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, sub_mul, ← pow_add, ← pow_add, he1, he2]
  field_simp [hp_ne]
  have hp1 : (p : ℝ) ^ (3 * k - i) * (p : ℝ) ^ 2 * (p : ℝ) ^ i = (p : ℝ) ^ (3 * k + 2) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hp2 : (p : ℝ) ^ (3 * k - i - 2) * (p : ℝ) ^ 2 * (p : ℝ) ^ i = (p : ℝ) ^ (3 * k) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hp3 : (p : ℝ) ^ (3 * k) * (p : ℝ) ^ 2 = (p : ℝ) ^ (3 * k + 2) := (pow_add _ _ _).symm
  rw [sub_mul, sub_mul, hp1, hp2, mul_sub, mul_one, hp3]

/-- For every prime $p$ and nonzero integer $m$, the normalized solution counts
$p^{-3k} N_{p,k}(m)$ stabilize and converge as $k \to \infty$ to
$(1 - p^{-2}) \sum_{j = 0}^{\nu_p(|m|)} p^{-j}$. -/
theorem tendsto_sigmaP {p : ℕ} (hp : p.Prime) {m : ℤ} (hm : m ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦ (pAdicSolCount p k m : ℝ) / (p : ℝ) ^ (3 * k))
      Filter.atTop
      (nhds ((1 - 1 / (p : ℝ) ^ 2) *
        ∑ j ∈ Finset.range (padicValNat p m.natAbs + 1), 1 / (p : ℝ) ^ j)) := by
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨10 * padicValNat p m.natAbs + 1,
    fun k hk ↦ ?_⟩)
  dsimp only
  rw [pAdicSolCount_eq hp hm (by omega), mul_assoc,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))]

/-- Closed-form evaluation of the local $p$-adic density $\sigma_p(m)$ for prime $p$ and nonzero
integer $m$. -/
theorem sigmaP_eq {p : ℕ} (hp : p.Prime) {m : ℤ} (hm : m ≠ 0) :
    sigmaP p m = (1 - 1 / (p : ℝ) ^ 2) *
      ∑ j ∈ Finset.range (padicValNat p m.natAbs + 1), 1 / (p : ℝ) ^ j := by
  rw [sigmaP_def]; exact (tendsto_sigmaP hp hm).limUnder_eq

/-- For every prime $p$ and nonzero integer $m$, the normalized quadratic determinant congruence
counts $p^{-3k} M_{p,k}(m)$ converge as $k \to \infty$ to $\sigma_p(m)$. -/
theorem tendsto_pAdicQuadDetCount {p : ℕ} (hp : p.Prime) {m : ℤ} (hm : m ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦ (pAdicQuadDetCount p k m : ℝ) / (p : ℝ) ^ (3 * k))
      Filter.atTop (nhds (sigmaP p m)) := by
  simp_rw [pAdicQuadDetCount_eq_pAdicSolCount, sigmaP_eq hp hm]; exact tendsto_sigmaP hp hm

private lemma reciprocalDivisorSum_prime_pow {p : ℕ} (hp : p.Prime) (v : ℕ) :
    Nat.reciprocalDivisorSum (p ^ v) = ∑ j ∈ Finset.range (v + 1), 1 / (p : ℝ) ^ j := by
  rw [Nat.reciprocalDivisorSum_def, Nat.divisors_prime_pow hp, Finset.sum_map]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [one_div]

private lemma reciprocalDivisorSum_prod_prime_pow (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (f : ℕ → ℕ) :
    Nat.reciprocalDivisorSum (∏ p ∈ s, p ^ f p) = ∏ p ∈ s, Nat.reciprocalDivisorSum (p ^ f p) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have ha_p : a.Prime := hs a (Finset.mem_insert_self a s)
    have hs_p : ∀ p ∈ s, p.Prime := fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime (a ^ f a) (∏ p ∈ s, p ^ f p) :=
      Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun p hp ↦
        ((Nat.coprime_primes ha_p (hs_p p hp)).mpr (ne_of_mem_of_not_mem hp ha).symm).pow_right _)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.reciprocalDivisorSum_mul_of_coprime hcop,
      ih hs_p]

/-- For every positive integer $h \ge 1$, the Euler product $\prod_p \sigma_p(h)$ converges
unconditionally to $(\mathrm{Re}\,\zeta(2))^{-1} \sum_{d \mid h} d^{-1}$. -/
theorem hasProd_singularSeries (h : ℕ) (hh : 1 ≤ h) :
    HasProd (fun p : Nat.Primes ↦ sigmaP (p : ℕ) (h : ℤ))
      ((riemannZeta 2).re⁻¹ * Nat.reciprocalDivisorSum h) := by
  have hh0 : h ≠ 0 := by omega
  have hm0 : (h : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hh0
  have h1 : HasProd (fun p : Nat.Primes ↦ (1 : ℝ) - 1 / (p : ℝ) ^ 2) ((riemannZeta 2).re⁻¹) := by
    have hC := EulerProduct.hasProd_primes_one_sub_inv_sq
    rw [HasProd] at hC ⊢
    have hre := (Complex.continuous_re.tendsto (6 / (Real.pi : ℂ) ^ 2)).comp hC
    have hpi2 : ((6 / Real.pi ^ 2 : ℝ) : ℂ) = 6 / (Real.pi : ℂ) ^ 2 := by push_cast; rfl
    have hz2 : (riemannZeta 2).re⁻¹ = (6 / (Real.pi : ℂ) ^ 2).re := by
      rw [re_riemannZeta_two, ← hpi2, Complex.ofReal_re, inv_div]
    rw [hz2]; refine hre.congr fun s ↦ ?_
    have hprod : (∏ p ∈ s, ((1 : ℂ) - 1 / (p : ℂ) ^ 2)) =
        (((∏ p ∈ s, ((1 : ℝ) - 1 / (p : ℝ) ^ 2)) : ℝ) : ℂ) := by push_cast; rfl
    simp only [Function.comp_def, hprod, Complex.ofReal_re]
  let g : Nat.Primes → ℝ := fun p ↦ ∑ j ∈ Finset.range (padicValNat (p : ℕ) h + 1), 1 / (p : ℝ) ^ j
  have h2 : HasProd g (Nat.reciprocalDivisorSum h) := by
    let S : Finset Nat.Primes :=
      h.primeFactors.attach.image fun x ↦ ⟨x.1, Nat.prime_of_mem_primeFactors x.2⟩
    have hbij : ∏ p ∈ S, g p =
        ∏ p ∈ h.primeFactors, Nat.reciprocalDivisorSum (p ^ h.factorization p) :=
      Finset.prod_bij (fun p _ ↦ (p : ℕ))
        (fun p hp ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp; exact x.2)
        (fun _ _ _ _ heq ↦ Subtype.ext heq)
        (fun p hp ↦ ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩,
          Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩)
        (fun p _ ↦ by
          have := Fact.mk p.prop
          dsimp only [g]
          rw [Nat.factorization_def h p.prop, ← Nat.padicValNat_def,
            reciprocalDivisorSum_prime_pow p.prop])
    have hfac_eq : Nat.reciprocalDivisorSum h =
        Nat.reciprocalDivisorSum (∏ p ∈ h.primeFactors, p ^ h.factorization p) := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hh0]
    rw [hfac_eq, reciprocalDivisorSum_prod_prime_pow h.primeFactors
        (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) h.factorization, ← hbij]
    refine hasProd_prod_of_ne_finset_one fun p hp ↦ ?_
    have hndvd : ¬ (p : ℕ) ∣ h := fun hdvd ↦ hp (Finset.mem_image.mpr
      ⟨⟨p, Nat.mem_primeFactors.mpr ⟨p.prop, hdvd, hh0⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
    dsimp only [g]
    rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hndvd]
    simp
  exact (h1.mul h2).congr_fun fun p ↦ by rw [sigmaP_eq p.prop hm0, Int.natAbs_natCast]

/-- Closed-form evaluation $\mathfrak{S}_h = (\mathrm{Re}\,\zeta(2))^{-1} \sum_{d \mid h} d^{-1}$
of the singular series for every positive integer $h \ge 1$. -/
theorem singularSeries_eq (h : ℕ) (hh : 1 ≤ h) :
    singularSeries (h : ℤ) = (riemannZeta 2).re⁻¹ * Nat.reciprocalDivisorSum h := by
  rw [singularSeries_def]; exact (hasProd_singularSeries h hh).tprod_eq

/-- For every positive integer $h \ge 1$, the Euler product $\prod_p \sigma_p(h)$ converges
unconditionally to `singularSeries h`. -/
theorem hasProd_singularSeries_self (h : ℕ) (hh : 1 ≤ h) :
    HasProd (fun p : Nat.Primes ↦ sigmaP (p : ℕ) (h : ℤ)) (singularSeries (h : ℤ)) := by
  rw [singularSeries_eq h hh]; exact hasProd_singularSeries h hh

end SingularSeries

end Papers.arxiv_2605_15434
