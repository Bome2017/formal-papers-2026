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

public import Papers.arxiv_2602_00322.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Block Spaces $\mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$ for Discrete Bourgain–Morrey Duality

This module defines $(q', p')$-blocks and the discrete block space
$\mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$, establishes local $\ell^1_{\mathrm{loc}}$
convergence of block decompositions, vector space operations, and the complete normed (Banach)
space structure under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_00322.holderConjugate_lt`: order reversal $q' < p'$ for conjugates.
* `Papers.arxiv_2602_00322.localLpSlice`: restriction of a sequence to $\ell^{p'}(I(j, k))$.
* `Papers.arxiv_2602_00322.IsDyadicBlock` and `Papers.arxiv_2602_00322.IsBlock`:
  $(q', p')$-blocks supported on dyadic intervals.
* `Papers.arxiv_2602_00322.IsBlockDecomposition`, `Papers.arxiv_2602_00322.MemBlockSpace`, and
  `Papers.arxiv_2602_00322.BlockSpace`: the Banach space $\mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$.

## Source correspondence

* Section 6.1 (Definitions 6.1 and 6.2): $(q', p')$-blocks and
  $\mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$ (`IsDyadicBlock`, `IsBlock`, `IsBlockDecomposition`,
  `MemBlockSpace`, `BlockSpace`).
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2602_00322

/-! ### Section 1: Holder conjugate inequalities and local slices -/

section ExponentHelpers

/-- If $1 < p < q < \infty$ with Hölder conjugates $p', q'$, then $q' < p'$. -/
theorem holderConjugate_lt {p q p' q' : ℝ≥0∞} [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp₁ : 1 < p) (hpq : p < q) (hq : q ≠ ∞) : q' < p' := by
  have hq₁ : 1 < q := hp₁.trans hpq
  have hp_top : p ≠ ∞ := (hpq.trans hq.lt_top).ne
  have h1 : p.toReal.HolderConjugate p'.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top
      ((ENNReal.HolderConjugate.lt_top_iff_one_lt p' p).2 hp₁).ne
  have h2 : q.toReal.HolderConjugate q'.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hq
      ((ENNReal.HolderConjugate.lt_top_iff_one_lt q' q).2 hq₁).ne
  have hp_lt_q : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal hp_top hq).mpr hpq
  have hinv_lt : (q.toReal)⁻¹ < (p.toReal)⁻¹ := inv_strictAnti₀ h1.pos hp_lt_q
  have hinv : p'.toReal⁻¹ < q'.toReal⁻¹ := by
    have hp_sum := h1.inv_add_inv_eq_one
    have hq_sum := h2.inv_add_inv_eq_one
    linarith
  have hq'_lt_p' : q'.toReal < p'.toReal := by
    simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr h1.symm.pos) hinv
  exact (ENNReal.toReal_lt_toReal
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt q' q).2 hq₁).ne
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt p' p).2 hp₁).ne).mp hq'_lt_p'

theorem inv_toReal_sub_inv_toReal_eq_conj {p q p' q' : ℝ≥0∞}
    [p.HolderConjugate p'] [q.HolderConjugate q'] :
    q⁻¹.toReal - p⁻¹.toReal = p'⁻¹.toReal - q'⁻¹.toReal := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := ENNReal.HolderConjugate.one_le p p'
  have hq1 : (1 : ℝ≥0∞) ≤ q := ENNReal.HolderConjugate.one_le q q'
  have hp'1 : (1 : ℝ≥0∞) ≤ p' := ENNReal.HolderConjugate.one_le p' p
  have hq'1 : (1 : ℝ≥0∞) ≤ q' := ENNReal.HolderConjugate.one_le q' q
  have hp_inv : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp1
  have hq_inv : q⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hq1
  have hp'_inv : p'⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp'1
  have hq'_inv : q'⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hq'1
  have hsum_p : p⁻¹.toReal + p'⁻¹.toReal = 1 := by
    rw [← ENNReal.toReal_add (hp_inv.trans_lt ENNReal.one_lt_top).ne
      (hp'_inv.trans_lt ENNReal.one_lt_top).ne, ENNReal.HolderConjugate.inv_add_inv_eq_one p p',
      ENNReal.toReal_one]
  have hsum_q : q⁻¹.toReal + q'⁻¹.toReal = 1 := by
    rw [← ENNReal.toReal_add (hq_inv.trans_lt ENNReal.one_lt_top).ne
      (hq'_inv.trans_lt ENNReal.one_lt_top).ne, ENNReal.HolderConjugate.inv_add_inv_eq_one q q',
      ENNReal.toReal_one]
  linarith

end ExponentHelpers

/-- Local $\ell^{p'}(I(j, k))$ slice of a sequence $a : \mathbb{Z} \to \mathbb{R}$. -/
def localLpSlice (p' : ℝ≥0∞) (j : ℕ) (k : ℤ) (a : ℤ → ℝ) :
    lp (fun _ : dyadicInterval j k ↦ ℝ) p' :=
  ⟨fun l ↦ a l.1, Memℓp.all _⟩

/-- Coordinate evaluation of `localLpSlice p' j k a`. -/
@[simp, grind =]
theorem localLpSlice_apply (p' : ℝ≥0∞) (j : ℕ) (k : ℤ) (a : ℤ → ℝ) (l : dyadicInterval j k) :
    localLpSlice p' j k a l = a l.1 := rfl

/-- `localLpSlice` maps `0` to `0`. -/
@[simp]
theorem localLpSlice_zero (p' : ℝ≥0∞) (j : ℕ) (k : ℤ) :
    localLpSlice p' j k 0 = 0 := rfl

/-- `localLpSlice` preserves addition. -/
@[simp]
theorem localLpSlice_add (p' : ℝ≥0∞) (j : ℕ) (k : ℤ) (a b : ℤ → ℝ) :
    localLpSlice p' j k (a + b) = localLpSlice p' j k a + localLpSlice p' j k b := rfl

/-- `localLpSlice` preserves negation. -/
@[simp]
theorem localLpSlice_neg (p' : ℝ≥0∞) (j : ℕ) (k : ℤ) (a : ℤ → ℝ) :
    localLpSlice p' j k (-a) = -localLpSlice p' j k a := rfl

/-- `localLpSlice` preserves subtraction. -/
@[simp]
theorem localLpSlice_sub (p' : ℝ≥0∞) (j : ℕ) (k : ℤ) (a b : ℤ → ℝ) :
    localLpSlice p' j k (a - b) = localLpSlice p' j k a - localLpSlice p' j k b := rfl

/-- `localLpSlice` commutes with real scalar multiplication. -/
@[simp]
theorem localLpSlice_smul (p' : ℝ≥0∞) (j : ℕ) (k : ℤ) (c : ℝ) (a : ℤ → ℝ) :
    localLpSlice p' j k (c • a) = c • localLpSlice p' j k a := rfl

/-- Explicit finite-sum formula for `‖localLpSlice p' j k a‖` when $1 \le p' < \infty$. -/
theorem norm_localLpSlice_eq {p' : ℝ≥0∞} [Fact (1 ≤ p')] (hp' : p' ≠ ∞)
    (j : ℕ) (k : ℤ) (a : ℤ → ℝ) :
    ‖localLpSlice p' j k a‖ =
      (∑ m ∈ dyadicInterval j k, |a m| ^ p'.toReal) ^ (1 / p'.toReal) := by
  have hpos : 0 < p'.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p')).ne' hp'
  rw [lp.norm_eq_tsum_rpow hpos, tsum_fintype, Finset.univ_eq_attach]
  congr 1
  rw [← Finset.sum_attach (s := dyadicInterval j k)]
  exact Finset.sum_congr rfl fun m _ ↦ by simp

/-- Pointwise domination by `‖localLpSlice p' j k a‖` on `dyadicInterval j k`. -/
theorem abs_le_norm_localLpSlice {p' : ℝ≥0∞} [Fact (1 ≤ p')] (j : ℕ) (k : ℤ)
    (a : ℤ → ℝ) {m : ℤ} (hm : m ∈ dyadicInterval j k) :
    |a m| ≤ ‖localLpSlice p' j k a‖ := by
  have hp0 : p' ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p')).ne'
  simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm hp0 (localLpSlice p' j k a) ⟨m, hm⟩

/-! ### Section 2: $(q', p')$-blocks -/

/-- A sequence $a : \mathbb{Z} \to \mathbb{R}$ is a $(q', p')$-block with respect to the dyadic
interval $I(j, k)$ if it vanishes outside $I(j, k)$ and satisfies
$\|a\|_{\ell^{p'}(I(j, k))} \le |I(j, k)|^{1/p' - 1/q'}$. -/
def IsDyadicBlock (p' q' : ℝ≥0∞) (j : ℕ) (k : ℤ) (a : ℤ → ℝ) : Prop :=
  (∀ m ∉ dyadicInterval j k, a m = 0) ∧
    ‖localLpSlice p' j k a‖ ≤ ((dyadicInterval j k).card : ℝ) ^ (p'⁻¹.toReal - q'⁻¹.toReal)

/-- Explicit unfolding of `IsDyadicBlock`. -/
theorem isDyadicBlock_def (p' q' : ℝ≥0∞) (j : ℕ) (k : ℤ) (a : ℤ → ℝ) :
    IsDyadicBlock p' q' j k a ↔
      (∀ m ∉ dyadicInterval j k, a m = 0) ∧
        ‖localLpSlice p' j k a‖ ≤ ((dyadicInterval j k).card : ℝ) ^ (p'⁻¹.toReal - q'⁻¹.toReal) :=
  Iff.rfl

/-- Explicit finite-sum characterization of `IsDyadicBlock` when $1 \le p' < \infty$. -/
theorem isDyadicBlock_iff_rpow {p' q' : ℝ≥0∞} [Fact (1 ≤ p')] (hp' : p' ≠ ∞)
    (j : ℕ) (k : ℤ) (a : ℤ → ℝ) :
    IsDyadicBlock p' q' j k a ↔
      (∀ m ∉ dyadicInterval j k, a m = 0) ∧
        (∑ m ∈ dyadicInterval j k, |a m| ^ p'.toReal) ^ (1 / p'.toReal) ≤
          ((dyadicInterval j k).card : ℝ) ^ (p'⁻¹.toReal - q'⁻¹.toReal) := by
  rw [isDyadicBlock_def, norm_localLpSlice_eq hp']

namespace IsDyadicBlock

variable {p' q' : ℝ≥0∞}

/-- The zero sequence is a $(q', p')$-block on every dyadic interval $I(j, k)$. -/
theorem zero (j : ℕ) (k : ℤ) :
    IsDyadicBlock p' q' j k 0 := by
  refine ⟨fun _ _ ↦ rfl, ?_⟩
  rw [localLpSlice_zero, lp.norm_zero]
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

variable [Fact (1 ≤ p')]

/-- Negation preserves $(q', p')$-blocks. -/
theorem neg {j : ℕ} {k : ℤ} {a : ℤ → ℝ} (ha : IsDyadicBlock p' q' j k a) :
    IsDyadicBlock p' q' j k (-a) := by
  refine ⟨fun m hm ↦ by simp [ha.1 m hm], ?_⟩
  rw [localLpSlice_neg, norm_neg]
  exact ha.2

/-- Scalar multiplication by `c` with `|c| ≤ 1` preserves $(q', p')$-blocks. -/
theorem smul_of_abs_le_one {j : ℕ} {k : ℤ} {c : ℝ} (hc : |c| ≤ 1) {a : ℤ → ℝ}
    (ha : IsDyadicBlock p' q' j k a) : IsDyadicBlock p' q' j k (c • a) := by
  refine ⟨fun m hm ↦ by simp [ha.1 m hm], ?_⟩
  rw [localLpSlice_smul, norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans ha.2

/-- Convex combinations of $(q', p')$-blocks on the same dyadic interval remain $(q', p')$-blocks
on that interval. -/
theorem convex_comb {j : ℕ} {k : ℤ} {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (ht : t₁ + t₂ ≤ 1) {a b : ℤ → ℝ}
    (ha : IsDyadicBlock p' q' j k a) (hb : IsDyadicBlock p' q' j k b) :
    IsDyadicBlock p' q' j k (t₁ • a + t₂ • b) := by
  refine ⟨fun m hm ↦ by simp [ha.1 m hm, hb.1 m hm], ?_⟩
  rw [localLpSlice_add, localLpSlice_smul, localLpSlice_smul]
  have hnorm : ‖t₁ • localLpSlice p' j k a + t₂ • localLpSlice p' j k b‖ ≤
      t₁ * ‖localLpSlice p' j k a‖ + t₂ * ‖localLpSlice p' j k b‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht₁,
      abs_of_nonneg ht₂]
  refine hnorm.trans ?_
  set R : ℝ := ((dyadicInterval j k).card : ℝ) ^ (p'⁻¹.toReal - q'⁻¹.toReal)
  have hR : 0 ≤ R := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc t₁ * ‖localLpSlice p' j k a‖ + t₂ * ‖localLpSlice p' j k b‖
      ≤ t₁ * R + t₂ * R := add_le_add (mul_le_mul_of_nonneg_left ha.2 ht₁)
          (mul_le_mul_of_nonneg_left hb.2 ht₂)
    _ = (t₁ + t₂) * R := by ring
    _ ≤ 1 * R := mul_le_mul_of_nonneg_right ht hR
    _ = R := one_mul R

/-- Pointwise bound on a $(q', p')$-block supported on $I(j, k)$:
$|a(m)| \le (2^{1/p' - 1/q'})^j$. -/
theorem abs_le {j : ℕ} {k : ℤ} {a : ℤ → ℝ} (ha : IsDyadicBlock p' q' j k a) (m : ℤ) :
    |a m| ≤ ((2 : ℝ) ^ (p'⁻¹.toReal - q'⁻¹.toReal)) ^ j := by
  by_cases hm : m ∈ dyadicInterval j k
  · refine (abs_le_norm_localLpSlice (p' := p') j k a hm).trans ?_
    refine ha.2.trans_eq ?_
    rw [card_dyadicInterval]
    push_cast
    exact two_pow_rpow_eq _ j
  · rw [ha.1 m hm, abs_zero]
    positivity

end IsDyadicBlock

/-- A sequence $a : \mathbb{Z} \to \mathbb{R}$ is a $(q', p')$-block if there exists some dyadic
interval $I(j, k)$ with respect to which it is a $(q', p')$-block. -/
def IsBlock (p' q' : ℝ≥0∞) (a : ℤ → ℝ) : Prop :=
  ∃ j k, IsDyadicBlock p' q' j k a

/-- Explicit unfolding of `IsBlock`. -/
theorem isBlock_def (p' q' : ℝ≥0∞) (a : ℤ → ℝ) :
    IsBlock p' q' a ↔ ∃ j k, IsDyadicBlock p' q' j k a := Iff.rfl

/-! ### Section 3: Automatic convergence of block series -/

section BlockConvergence

private theorem blockRatio_lt_one (p' q' : ℝ≥0∞) [Fact (1 ≤ q')] [Fact (q' < p')] :
    (2 : ℝ) ^ (p'⁻¹.toReal - q'⁻¹.toReal) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (inv_toReal_sub_inv_toReal_neg (Fact.out : q' < p'))

private theorem one_sub_blockRatio_pos (p' q' : ℝ≥0∞) [Fact (1 ≤ q')] [Fact (q' < p')] :
    0 < 1 - (2 : ℝ) ^ (p'⁻¹.toReal - q'⁻¹.toReal) :=
  sub_pos.mpr (blockRatio_lt_one p' q')

/-- For any $\ell^{r'}$-sequence of coefficients $\lambda$ and dyadic $(q', p')$-blocks
$a_{j, k}$ supported on $I(j, k)$, the scalar series $\sum_{(j, k)} |\lambda_{j, k} a_{j, k}(m)|$
converges at every $m \in \mathbb{Z}$ and is bounded by $(1 - 2^{1/p' - 1/q'})^{-1} \|\lambda\|$. -/
theorem summable_block_series {p' q' r' : ℝ≥0∞} [Fact (1 ≤ p')] [Fact (1 ≤ q')] [Fact (q' < p')]
    [Fact (1 ≤ r')] (lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r')
    {a : ℕ × ℤ → ℤ → ℝ} (ha : ∀ jk : ℕ × ℤ, IsDyadicBlock p' q' jk.1 jk.2 (a jk))
    (m : ℤ) :
    Summable (fun jk : ℕ × ℤ ↦ |lam jk * a jk m|) ∧
      ∑' jk : ℕ × ℤ, |lam jk * a jk m| ≤
        (1 - (2 : ℝ) ^ (p'⁻¹.toReal - q'⁻¹.toReal))⁻¹ * ‖lam‖ := by
  have hr0 : r' ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r')).ne'
  set rho : ℝ := (2 : ℝ) ^ (p'⁻¹.toReal - q'⁻¹.toReal)
  have hrho_nonneg : 0 ≤ rho := by positivity
  have hrho_lt : rho < 1 := blockRatio_lt_one p' q'
  let g : ℕ → ℕ × ℤ := fun j ↦ (j, dyadicIndex j m)
  have hg_inj : Function.Injective g := fun _ _ h ↦ congr_arg Prod.fst h
  have hvanish : ∀ jk : ℕ × ℤ, jk ∉ Set.range g → |lam jk * a jk m| = 0 := by
    rintro ⟨j, k⟩ hnot
    have hk : k ≠ dyadicIndex j m := fun h ↦ hnot ⟨j, Prod.ext rfl h.symm⟩
    have hm : m ∉ dyadicInterval j k := by
      rw [mem_dyadicInterval_iff_dyadicIndex]; exact hk.symm
    rw [(ha (j, k)).1 m hm, mul_zero, abs_zero]
  have hterm : ∀ j : ℕ, |lam (g j) * a (g j) m| ≤ ‖lam‖ * rho ^ j := by
    intro j
    rw [abs_mul]
    have hlam : |lam (g j)| ≤ ‖lam‖ := by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm hr0 lam (g j)
    have ha_bd : |a (g j) m| ≤ rho ^ j := (ha (g j)).abs_le m
    exact mul_le_mul hlam ha_bd (abs_nonneg _) (norm_nonneg _)
  have hdom : Summable fun j : ℕ ↦ ‖lam‖ * rho ^ j :=
    (summable_geometric_of_lt_one hrho_nonneg hrho_lt).mul_left ‖lam‖
  have hsum_g : Summable fun j : ℕ ↦ |lam (g j) * a (g j) m| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm hdom
  have hsum : Summable fun jk : ℕ × ℤ ↦ |lam jk * a jk m| :=
    (hg_inj.summable_iff hvanish).mp hsum_g
  refine ⟨hsum, ?_⟩
  have hsupp : Function.support (fun jk : ℕ × ℤ ↦ |lam jk * a jk m|) ⊆ Set.range g := by
    intro jk hjk
    by_contra hnot
    exact hjk (hvanish jk hnot)
  rw [← hg_inj.tsum_eq hsupp]
  calc ∑' j : ℕ, |lam (g j) * a (g j) m|
      ≤ ∑' j : ℕ, ‖lam‖ * rho ^ j := hsum_g.tsum_le_tsum hterm hdom
    _ = ‖lam‖ * ∑' j : ℕ, rho ^ j := tsum_mul_left
    _ = ‖lam‖ * (1 - rho)⁻¹ := by rw [tsum_geometric_of_lt_one hrho_nonneg hrho_lt]
    _ = (1 - rho)⁻¹ * ‖lam‖ := mul_comm _ _

/-- Equivalence between coordinatewise convergence of a $(q', p')$-block series and
$\ell^1_{\mathrm{loc}}(\mathbb{Z})$ convergence on every finite set $K \subset \mathbb{Z}$. -/
theorem hasSum_block_iff_tendsto_l1loc {r' : ℝ≥0∞} (lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r')
    (a : ℕ × ℤ → ℤ → ℝ) (x : ℤ → ℝ) :
    (∀ m : ℤ, HasSum (fun jk : ℕ × ℤ ↦ lam jk * a jk m) (x m)) ↔
      ∀ K : Finset ℤ,
        Tendsto (fun F : Finset (ℕ × ℤ) ↦ ∑ m ∈ K, |x m - ∑ jk ∈ F, lam jk * a jk m|)
          atTop (𝓝 0) := by
  constructor
  · intro hsum K
    have hcoord : ∀ m ∈ K,
        Tendsto (fun F : Finset (ℕ × ℤ) ↦ |x m - ∑ jk ∈ F, lam jk * a jk m|) atTop (𝓝 0) := by
      intro m _
      have ht : Tendsto (fun F : Finset (ℕ × ℤ) ↦ x m - ∑ jk ∈ F, lam jk * a jk m) atTop
          (𝓝 (x m - x m)) := tendsto_const_nhds.sub (hsum m)
      rw [sub_self] at ht
      simpa [abs_zero] using ht.abs
    have hsum_tendsto : Tendsto
        (fun F : Finset (ℕ × ℤ) ↦ ∑ m ∈ K, |x m - ∑ jk ∈ F, lam jk * a jk m|)
        atTop (𝓝 (∑ m ∈ K, (0 : ℝ))) := by
      classical
      clear hsum
      induction K using Finset.induction_on with
      | empty => simp
      | @insert m K hm ih =>
          simp only [Finset.sum_insert hm]
          exact (hcoord m (Finset.mem_insert_self m K)).add
            (ih fun y hy ↦ hcoord y (Finset.mem_insert_of_mem hy))
    simpa only [Finset.sum_const_zero] using hsum_tendsto
  · intro hloc m
    have hK := hloc {m}
    simp only [Finset.sum_singleton] at hK
    rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
    refine hK.congr fun F ↦ ?_
    rw [Real.norm_eq_abs, abs_sub_comm]

end BlockConvergence

/-! ### Section 4: Admissible block decompositions and `BlockSpace` -/

/-- A pair $(\lambda, a)$ with $\lambda \in \ell^{r'}(\mathbb{N}_0 \times \mathbb{Z})$ and
dyadic $(q', p')$-blocks $a_{j, k}$ supported on $I(j, k)$ is an admissible block decomposition
of $x : \mathbb{Z} \to \mathbb{R}$ if $x(m) = \sum_{j, k} \lambda_{j, k} a_{j, k}(m)$ for all
$m \in \mathbb{Z}$. -/
def IsBlockDecomposition (p' q' r' : ℝ≥0∞) (x : ℤ → ℝ)
    (lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r') (a : ℕ × ℤ → ℤ → ℝ) : Prop :=
  (∀ jk : ℕ × ℤ, IsDyadicBlock p' q' jk.1 jk.2 (a jk)) ∧
    ∀ m : ℤ, HasSum (fun jk : ℕ × ℤ ↦ lam jk * a jk m) (x m)

/-- Membership predicate for the block space $\mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$. -/
def MemBlockSpace (p' q' r' : ℝ≥0∞) (x : ℤ → ℝ) : Prop :=
  ∃ (lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r') (a : ℕ × ℤ → ℤ → ℝ),
    IsBlockDecomposition p' q' r' x lam a

/-- Explicit unfolding of `IsBlockDecomposition`. -/
theorem isBlockDecomposition_def (p' q' r' : ℝ≥0∞) (x : ℤ → ℝ)
    (lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r') (a : ℕ × ℤ → ℤ → ℝ) :
    IsBlockDecomposition p' q' r' x lam a ↔
      (∀ jk : ℕ × ℤ, IsDyadicBlock p' q' jk.1 jk.2 (a jk)) ∧
        ∀ m : ℤ, HasSum (fun jk : ℕ × ℤ ↦ lam jk * a jk m) (x m) :=
  Iff.rfl

/-- Explicit unfolding of `MemBlockSpace`. -/
theorem memBlockSpace_def (p' q' r' : ℝ≥0∞) (x : ℤ → ℝ) :
    MemBlockSpace p' q' r' x ↔
      ∃ (lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r') (a : ℕ × ℤ → ℤ → ℝ),
        IsBlockDecomposition p' q' r' x lam a :=
  Iff.rfl

private theorem isBlockDecomposition_zero (p' q' r' : ℝ≥0∞) :
    IsBlockDecomposition p' q' r' 0 0 (fun _ ↦ 0) :=
  ⟨fun jk ↦ IsDyadicBlock.zero jk.1 jk.2, fun _ ↦ by
    simpa only [lp.coeFn_zero, Pi.zero_apply, zero_mul] using hasSum_zero⟩

private theorem isBlockDecomposition_neg {p' q' r' : ℝ≥0∞} [Fact (1 ≤ p')] {x : ℤ → ℝ}
    {lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r'} {a : ℕ × ℤ → ℤ → ℝ}
    (hx : IsBlockDecomposition p' q' r' x lam a) :
    IsBlockDecomposition p' q' r' (-x) lam (fun jk ↦ -a jk) :=
  ⟨fun jk ↦ (hx.1 jk).neg, fun m ↦ by
    simpa only [Pi.neg_apply, mul_neg] using (hx.2 m).neg⟩

private theorem isBlockDecomposition_smul {p' q' r' : ℝ≥0∞} (c : ℝ) {x : ℤ → ℝ}
    {lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r'} {a : ℕ × ℤ → ℤ → ℝ}
    (hx : IsBlockDecomposition p' q' r' x lam a) :
    IsBlockDecomposition p' q' r' (c • x) (c • lam) a :=
  ⟨hx.1, fun m ↦ by
    simpa only [Pi.smul_apply, lp.coeFn_smul, smul_eq_mul, mul_assoc] using
      (hx.2 m).mul_left c⟩

private theorem isBlockDecomposition_add {p' q' r' : ℝ≥0∞} [Fact (1 ≤ p')] [Fact (1 ≤ r')]
    {x y : ℤ → ℝ} {lam₁ lam₂ : lp (fun _ : ℕ × ℤ ↦ ℝ) r'} {a₁ a₂ : ℕ × ℤ → ℤ → ℝ}
    (hx : IsBlockDecomposition p' q' r' x lam₁ a₁)
    (hy : IsBlockDecomposition p' q' r' y lam₂ a₂) :
    ∃ (nu : lp (fun _ : ℕ × ℤ ↦ ℝ) r') (c : ℕ × ℤ → ℤ → ℝ),
      IsBlockDecomposition p' q' r' (x + y) nu c ∧ ‖nu‖ ≤ ‖lam₁‖ + ‖lam₂‖ := by
  have hnu_mem : Memℓp (fun jk : ℕ × ℤ ↦ |lam₁ jk| + |lam₂ jk|) r' := by
    have h1 : Memℓp (fun jk : ℕ × ℤ ↦ |lam₁ jk|) r' :=
      (lp.memℓp lam₁).mono' fun jk ↦ by simp [Real.norm_eq_abs]
    have h2 : Memℓp (fun jk : ℕ × ℤ ↦ |lam₂ jk|) r' :=
      (lp.memℓp lam₂).mono' fun jk ↦ by simp [Real.norm_eq_abs]
    exact h1.add h2
  let nu : lp (fun _ : ℕ × ℤ ↦ ℝ) r' := ⟨fun jk ↦ |lam₁ jk| + |lam₂ jk|, hnu_mem⟩
  let c : ℕ × ℤ → ℤ → ℝ := fun jk ↦
    if |lam₁ jk| + |lam₂ jk| = 0 then 0
    else (|lam₁ jk| + |lam₂ jk|)⁻¹ • (lam₁ jk • a₁ jk + lam₂ jk • a₂ jk)
  have hnu_le : ‖nu‖ ≤ ‖lam₁‖ + ‖lam₂‖ := by
    let absL₁ : lp (fun _ : ℕ × ℤ ↦ ℝ) r' :=
      ⟨fun jk ↦ |lam₁ jk|, (lp.memℓp lam₁).mono' fun jk ↦ by simp [Real.norm_eq_abs]⟩
    let absL₂ : lp (fun _ : ℕ × ℤ ↦ ℝ) r' :=
      ⟨fun jk ↦ |lam₂ jk|, (lp.memℓp lam₂).mono' fun jk ↦ by simp [Real.norm_eq_abs]⟩
    have hsum_eq : nu = absL₁ + absL₂ := by ext jk; rfl
    have hnorm₁ : ‖absL₁‖ ≤ ‖lam₁‖ :=
      lp.norm_mono (zero_lt_one.trans_le (Fact.out : 1 ≤ r')).ne' fun jk ↦ by
        simp [absL₁, Real.norm_eq_abs]
    have hnorm₂ : ‖absL₂‖ ≤ ‖lam₂‖ :=
      lp.norm_mono (zero_lt_one.trans_le (Fact.out : 1 ≤ r')).ne' fun jk ↦ by
        simp [absL₂, Real.norm_eq_abs]
    rw [hsum_eq]
    exact (norm_add_le absL₁ absL₂).trans (add_le_add hnorm₁ hnorm₂)
  refine ⟨nu, c, ⟨fun jk ↦ ?_, fun m ↦ ?_⟩, hnu_le⟩
  · dsimp only [c]
    split_ifs with h0
    · exact IsDyadicBlock.zero jk.1 jk.2
    · have hpos : 0 < |lam₁ jk| + |lam₂ jk| :=
        lt_of_le_of_ne (by positivity) (Ne.symm h0)
      let t₁ : ℝ := |lam₁ jk| / (|lam₁ jk| + |lam₂ jk|)
      let t₂ : ℝ := |lam₂ jk| / (|lam₁ jk| + |lam₂ jk|)
      let b₁ : ℤ → ℝ := if lam₁ jk = 0 then 0 else (lam₁ jk / |lam₁ jk|) • a₁ jk
      let b₂ : ℤ → ℝ := if lam₂ jk = 0 then 0 else (lam₂ jk / |lam₂ jk|) • a₂ jk
      have hb₁ : IsDyadicBlock p' q' jk.1 jk.2 b₁ := by
        dsimp only [b₁]; split_ifs with h1
        · exact IsDyadicBlock.zero jk.1 jk.2
        · refine (hx.1 jk).smul_of_abs_le_one ?_
          rw [abs_div, abs_abs, div_self (abs_ne_zero.mpr h1)]
      have hb₂ : IsDyadicBlock p' q' jk.1 jk.2 b₂ := by
        dsimp only [b₂]; split_ifs with h2
        · exact IsDyadicBlock.zero jk.1 jk.2
        · refine (hy.1 jk).smul_of_abs_le_one ?_
          rw [abs_div, abs_abs, div_self (abs_ne_zero.mpr h2)]
      have hconv : IsDyadicBlock p' q' jk.1 jk.2 (t₁ • b₁ + t₂ • b₂) :=
        IsDyadicBlock.convex_comb (div_nonneg (abs_nonneg _) hpos.le)
          (div_nonneg (abs_nonneg _) hpos.le)
          (by dsimp only [t₁, t₂]; rw [← add_div, div_self hpos.ne']) hb₁ hb₂
      have hceq : (|lam₁ jk| + |lam₂ jk|)⁻¹ • (lam₁ jk • a₁ jk + lam₂ jk • a₂ jk) =
          t₁ • b₁ + t₂ • b₂ := by
        ext m
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, t₁, t₂, b₁, b₂]
        by_cases h1 : lam₁ jk = 0 <;> by_cases h2 : lam₂ jk = 0
        · simp [h1, h2]
        · simp [h1, h2]; ring
        · simp [h1, h2]; ring
        · rw [ite_eq_right h1, ite_eq_right h2]
          simp only [Pi.smul_apply, smul_eq_mul]
          have ha1 : |lam₁ jk| ≠ 0 := abs_ne_zero.mpr h1
          have ha2 : |lam₂ jk| ≠ 0 := abs_ne_zero.mpr h2
          field_simp [hpos.ne', ha1, ha2]
      rw [hceq]
      exact hconv
  · have hterm : ∀ jk : ℕ × ℤ, nu jk * c jk m = lam₁ jk * a₁ jk m + lam₂ jk * a₂ jk m := by
      intro jk
      dsimp only [nu, c]
      split_ifs with h0
      · have h1 : lam₁ jk = 0 := abs_eq_zero.mp (le_antisymm
          (by linarith [abs_nonneg (lam₂ jk)]) (abs_nonneg _))
        have h2 : lam₂ jk = 0 := abs_eq_zero.mp (le_antisymm
          (by linarith [abs_nonneg (lam₁ jk)]) (abs_nonneg _))
        simp [h1, h2]
      · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
    simpa only [hterm, Pi.add_apply] using (hx.2 m).add (hy.2 m)

namespace MemBlockSpace

variable {p' q' r' : ℝ≥0∞}

/-- The zero sequence belongs to `MemBlockSpace`. -/
theorem zero : MemBlockSpace p' q' r' 0 :=
  ⟨0, fun _ ↦ 0, isBlockDecomposition_zero p' q' r'⟩

/-- Scalar multiplication preserves `MemBlockSpace`. -/
theorem smul (c : ℝ) {x : ℤ → ℝ} (hx : MemBlockSpace p' q' r' x) :
    MemBlockSpace p' q' r' (c • x) :=
  let ⟨lam, a, hx⟩ := hx
  ⟨c • lam, a, isBlockDecomposition_smul c hx⟩

variable [Fact (1 ≤ p')]

/-- Negation preserves `MemBlockSpace`. -/
theorem neg {x : ℤ → ℝ} (hx : MemBlockSpace p' q' r' x) : MemBlockSpace p' q' r' (-x) :=
  let ⟨lam, a, hxa⟩ := hx
  ⟨lam, fun jk ↦ -a jk, isBlockDecomposition_neg hxa⟩

variable [Fact (1 ≤ r')]

/-- Addition preserves `MemBlockSpace`. -/
theorem add {x y : ℤ → ℝ} (hx : MemBlockSpace p' q' r' x) (hy : MemBlockSpace p' q' r' y) :
    MemBlockSpace p' q' r' (x + y) := by
  rcases hx with ⟨lam₁, a₁, hx⟩
  rcases hy with ⟨lam₂, a₂, hy⟩
  obtain ⟨nu, c, hc, _⟩ := isBlockDecomposition_add hx hy
  exact ⟨nu, c, hc⟩

/-- Subtraction preserves `MemBlockSpace`. -/
theorem sub {x y : ℤ → ℝ} (hx : MemBlockSpace p' q' r' x) (hy : MemBlockSpace p' q' r' y) :
    MemBlockSpace p' q' r' (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

end MemBlockSpace

/-- The discrete block space $\mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$ consisting of sequences
admitting a convergent $(q', p')$-block decomposition with $\ell^{r'}$ coefficients. -/
@[ext]
structure BlockSpace (p' q' r' : ℝ≥0∞) : Type where
  /-- Underlying real-valued sequence on $\mathbb{Z}$. -/
  toFun : ℤ → ℝ
  /-- Existence of an admissible block decomposition. -/
  mem' : MemBlockSpace p' q' r' toFun

namespace BlockSpace

section Algebra

variable {p' q' r' : ℝ≥0∞}

instance instFunLike : FunLike (BlockSpace p' q' r') ℤ ℝ where
  coe := BlockSpace.toFun
  coe_injective x y h := by cases x; cases y; congr

/-- Coercion of `x : BlockSpace p' q' r'` to `ℤ → ℝ`. -/
@[simp] theorem toFun_eq_coe (x : BlockSpace p' q' r') : x.toFun = ⇑x := rfl

/-- Constructor evaluation for `BlockSpace`. -/
@[simp, grind =]
theorem mk_apply (x : ℤ → ℝ) (hx : MemBlockSpace p' q' r' x) (k : ℤ) :
    (⟨x, hx⟩ : BlockSpace p' q' r') k = x k := rfl

/-- Every element of `BlockSpace` satisfies `MemBlockSpace`. -/
theorem mem (x : BlockSpace p' q' r') : MemBlockSpace p' q' r' x := x.mem'

section VectorSpace

variable [Fact (1 ≤ p')] [Fact (1 ≤ r')]

instance instAddCommGroup : AddCommGroup (BlockSpace p' q' r') where
  zero := ⟨0, by exact MemBlockSpace.zero⟩
  add x y := ⟨⇑x + ⇑y, by exact x.mem.add y.mem⟩
  neg x := ⟨-⇑x, by exact x.mem.neg⟩
  sub x y := ⟨⇑x - ⇑y, by exact x.mem.sub y.mem⟩
  nsmul n x := ⟨n • ⇑x, by
    have heq : n • ⇑x = (n : ℝ) • ⇑x := by ext k; simp [nsmul_eq_mul]
    exact heq ▸ x.mem.smul (n : ℝ)⟩
  zsmul n x := ⟨n • ⇑x, by
    have heq : n • ⇑x = (n : ℝ) • ⇑x := by ext k; simp [zsmul_eq_mul]
    exact heq ▸ x.mem.smul (n : ℝ)⟩
  add_assoc x y z := by ext k; exact add_assoc (x k) (y k) (z k)
  zero_add x := by ext k; exact zero_add (x k)
  add_zero x := by ext k; exact add_zero (x k)
  nsmul_zero x := by ext k; exact zero_nsmul (x k)
  nsmul_succ n x := by ext k; exact succ_nsmul (x k) n
  zsmul_zero' x := by ext k; exact zero_zsmul (x k)
  zsmul_succ' n x := by
    ext k; change (((n + 1 : ℕ) : ℤ) • x k) = (n : ℤ) • x k + x k
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n x := by
    ext k; change Int.negSucc n • x k = -((n.succ : ℤ) • x k)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel x := by ext k; exact neg_add_cancel (x k)
  add_comm x y := by ext k; exact add_comm (x k) (y k)
  sub_eq_add_neg x y := by ext k; exact sub_eq_add_neg (x k) (y k)

instance instModule : Module ℝ (BlockSpace p' q' r') where
  smul c x := ⟨c • ⇑x, by exact x.mem.smul c⟩
  one_smul x := by ext k; exact one_smul ℝ (x k)
  mul_smul a b x := by ext k; exact mul_smul a b (x k)
  smul_zero a := by ext k; exact smul_zero (M := ℝ) a
  smul_add a x y := by ext k; exact mul_add a (x k) (y k)
  add_smul a b x := by ext k; exact add_mul a b (x k)
  zero_smul x := by ext k; exact zero_mul (x k)

/-- Coercion of `0` in `BlockSpace` to `ℤ → ℝ`. -/
@[simp, grind =] theorem coe_zero : ⇑(0 : BlockSpace p' q' r') = 0 := rfl
/-- Coercion of `x + y` in `BlockSpace` to `ℤ → ℝ`. -/
@[simp, grind =] theorem coe_add (x y : BlockSpace p' q' r') : ⇑(x + y) = ⇑x + ⇑y := rfl
/-- Coercion of `-x` in `BlockSpace` to `ℤ → ℝ`. -/
@[simp, grind =] theorem coe_neg (x : BlockSpace p' q' r') : ⇑(-x) = -⇑x := rfl
/-- Coercion of `x - y` in `BlockSpace` to `ℤ → ℝ`. -/
@[simp, grind =] theorem coe_sub (x y : BlockSpace p' q' r') : ⇑(x - y) = ⇑x - ⇑y := rfl
/-- Coercion of `c • x` in `BlockSpace` to `ℤ → ℝ`. -/
@[simp, grind =] theorem coe_smul (c : ℝ) (x : BlockSpace p' q' r') : ⇑(c • x) = c • ⇑x := rfl

/-- Evaluation of `0` at `k`. -/
@[simp, grind =] theorem zero_apply (k : ℤ) : (0 : BlockSpace p' q' r') k = 0 := rfl
/-- Evaluation of `x + y` at `k`. -/
@[simp, grind =]
theorem add_apply (x y : BlockSpace p' q' r') (k : ℤ) : (x + y) k = x k + y k := rfl
/-- Evaluation of `-x` at `k`. -/
@[simp, grind =] theorem neg_apply (x : BlockSpace p' q' r') (k : ℤ) : (-x) k = -x k := rfl
/-- Evaluation of `x - y` at `k`. -/
@[simp, grind =]
theorem sub_apply (x y : BlockSpace p' q' r') (k : ℤ) : (x - y) k = x k - y k := rfl
/-- Evaluation of `c • x` at `k`. -/
@[simp, grind =]
theorem smul_apply (c : ℝ) (x : BlockSpace p' q' r') (k : ℤ) : (c • x) k = c * x k := rfl

/-- Coercion of a finite sum in `BlockSpace` to `ℤ → ℝ`. -/
@[simp, grind =]
theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → BlockSpace p' q' r') :
    ⇑(∑ i ∈ s, f i) = ∑ i ∈ s, ⇑(f i) :=
  map_sum ({ toFun := DFunLike.coe, map_zero' := coe_zero, map_add' := coe_add } :
    BlockSpace p' q' r' →+ (ℤ → ℝ)) f s

/-- Coordinate evaluation of a finite sum in `BlockSpace`. -/
@[simp, grind =]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → BlockSpace p' q' r') (k : ℤ) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by rw [coe_sum, Finset.sum_apply]

end VectorSpace

end Algebra

section BanachStructure

private def decompNormSet {p' q' r' : ℝ≥0∞} (x : BlockSpace p' q' r') : Set ℝ :=
  {c : ℝ | ∃ lam a, IsBlockDecomposition p' q' r' x lam a ∧ c = ‖lam‖}

private theorem decompNormSet_nonempty {p' q' r' : ℝ≥0∞}
    (x : BlockSpace p' q' r') : (decompNormSet x).Nonempty := by
  rcases x.mem with ⟨lam, a, h⟩
  exact ⟨‖lam‖, lam, a, h, rfl⟩

private theorem decompNormSet_bddBelow {p' q' r' : ℝ≥0∞} [Fact (1 ≤ r')]
    (x : BlockSpace p' q' r') : BddBelow (decompNormSet x) :=
  ⟨0, by rintro c ⟨lam, _, _, rfl⟩; exact norm_nonneg _⟩

section NormDefs

variable {p' q' r' : ℝ≥0∞}

instance instNorm : Norm (BlockSpace p' q' r') where
  norm x := sInf {c : ℝ | ∃ lam a, IsBlockDecomposition p' q' r' x lam a ∧ c = ‖lam‖}

/-- The block-space norm is the infimum of `‖λ‖` over all admissible decompositions. -/
theorem norm_eq_sInf (x : BlockSpace p' q' r') :
    ‖x‖ = sInf {c : ℝ | ∃ lam a, IsBlockDecomposition p' q' r' x lam a ∧ c = ‖lam‖} := rfl

/-- Every admissible decomposition bounds the block-space norm from above. -/
theorem norm_le_of_isBlockDecomposition [Fact (1 ≤ r')] {x : BlockSpace p' q' r'}
    {lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r'} {a : ℕ × ℤ → ℤ → ℝ}
    (hx : IsBlockDecomposition p' q' r' x lam a) : ‖x‖ ≤ ‖lam‖ :=
  csInf_le (decompNormSet_bddBelow x) ⟨lam, a, hx, rfl⟩

/-- Nonnegativity of the block-space norm. -/
theorem norm_nonneg' [Fact (1 ≤ r')] (x : BlockSpace p' q' r') : 0 ≤ ‖x‖ :=
  le_csInf (decompNormSet_nonempty x) (by rintro _ ⟨lam, _, _, rfl⟩; exact norm_nonneg _)

/-- Near-infimal admissible decomposition witness for `x : BlockSpace p' q' r'`. -/
theorem exists_isBlockDecomposition_norm_lt {x : BlockSpace p' q' r'} {ε : ℝ} (hε : 0 < ε) :
    ∃ (lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r') (a : ℕ × ℤ → ℤ → ℝ),
      IsBlockDecomposition p' q' r' x lam a ∧ ‖lam‖ < ‖x‖ + ε := by
  obtain ⟨c, ⟨lam, a, hdec, rfl⟩, hc⟩ :=
    Real.lt_sInf_add_pos (decompNormSet_nonempty x) hε
  exact ⟨lam, a, hdec, hc⟩

variable [Fact (1 ≤ p')]

private theorem norm_zero_block [Fact (1 ≤ r')] : ‖(0 : BlockSpace p' q' r')‖ = 0 := by
  refine le_antisymm ?_ (norm_nonneg' _)
  simpa using norm_le_of_isBlockDecomposition (x := (0 : BlockSpace p' q' r'))
    (isBlockDecomposition_zero p' q' r')

private theorem norm_neg_block [Fact (1 ≤ r')] (x : BlockSpace p' q' r') : ‖-x‖ = ‖x‖ := by
  have hle : ∀ y : BlockSpace p' q' r', ‖-y‖ ≤ ‖y‖ := by
    intro y
    refine le_csInf (decompNormSet_nonempty y) ?_
    rintro _ ⟨lam, a, hdec, rfl⟩
    exact norm_le_of_isBlockDecomposition (x := -y) (isBlockDecomposition_neg hdec)
  refine le_antisymm (hle x) ?_
  simpa only [neg_neg] using hle (-x)

private theorem norm_add_le_block [Fact (1 ≤ r')] (x y : BlockSpace p' q' r') :
    ‖x + y‖ ≤ ‖x‖ + ‖y‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨lam₁, a₁, hx, hlt₁⟩ := exists_isBlockDecomposition_norm_lt (x := x) (half_pos hε)
  obtain ⟨lam₂, a₂, hy, hlt₂⟩ := exists_isBlockDecomposition_norm_lt (x := y) (half_pos hε)
  obtain ⟨nu, c, hc, hnu⟩ := isBlockDecomposition_add hx hy
  have hnorm := norm_le_of_isBlockDecomposition (x := x + y) hc
  linarith

private theorem norm_smul_le_block [Fact (1 ≤ r')] (c : ℝ) (x : BlockSpace p' q' r') :
    ‖c • x‖ ≤ ‖c‖ * ‖x‖ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [norm_zero_block]
  · rw [Real.norm_eq_abs]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨lam, a, hdec, hlt⟩ :=
      exists_isBlockDecomposition_norm_lt (x := x) (ε := ε / |c|) (div_pos hε hc_pos)
    have hsm := norm_le_of_isBlockDecomposition (x := c • x) (isBlockDecomposition_smul c hdec)
    calc ‖c • x‖ ≤ ‖c • lam‖ := hsm
      _ = |c| * ‖lam‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |c| * (‖x‖ + ε / |c|) := mul_le_mul_of_nonneg_left hlt.le hc_pos.le
      _ = |c| * ‖x‖ + ε := by field_simp [hc_pos.ne']

end NormDefs

variable {p' q' r' : ℝ≥0∞} [Fact (1 ≤ p')] [Fact (1 ≤ q')] [Fact (q' < p')] [Fact (1 ≤ r')]

/-- Coordinate domination by the block-space norm:
$|x(m)| \le (1 - 2^{1/p' - 1/q'})^{-1} \|x\|$. -/
theorem norm_apply_le_norm (x : BlockSpace p' q' r') (m : ℤ) :
    |x m| ≤ (1 - (2 : ℝ) ^ (p'⁻¹.toReal - q'⁻¹.toReal))⁻¹ * ‖x‖ := by
  set C : ℝ := (1 - (2 : ℝ) ^ (p'⁻¹.toReal - q'⁻¹.toReal))⁻¹
  have hC : 0 < C := inv_pos.mpr (one_sub_blockRatio_pos p' q')
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨lam, a, hdec, hlt⟩ :=
    exists_isBlockDecomposition_norm_lt (x := x) (ε := ε / C) (div_pos hε hC)
  obtain ⟨hsum, hbound⟩ := summable_block_series lam hdec.1 m
  have hxm : |x m| ≤ ∑' jk : ℕ × ℤ, |lam jk * a jk m| := by
    rw [← (hdec.2 m).tsum_eq]
    have hnorm_sum : Summable (fun jk : ℕ × ℤ ↦ ‖lam jk * a jk m‖) := by
      simpa only [Real.norm_eq_abs] using hsum
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
  calc |x m| ≤ C * ‖lam‖ := hxm.trans hbound
    _ ≤ C * (‖x‖ + ε / C) := mul_le_mul_of_nonneg_left hlt.le hC.le
    _ = C * ‖x‖ + ε := by field_simp [hC.ne']

private theorem eq_zero_of_norm_eq_zero_block {x : BlockSpace p' q' r'} (hx : ‖x‖ = 0) :
    x = 0 := by
  ext m
  have h := norm_apply_le_norm x m
  rw [hx, mul_zero, abs_nonpos_iff] at h
  exact h

instance instNormedAddCommGroup : NormedAddCommGroup (BlockSpace p' q' r') :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ ‖x‖
      map_zero' := by exact norm_zero_block
      add_le' := by exact norm_add_le_block
      neg' := by exact norm_neg_block
      eq_zero_of_map_eq_zero' := by exact fun _ hx ↦ eq_zero_of_norm_eq_zero_block hx }

instance instNormedSpace : NormedSpace ℝ (BlockSpace p' q' r') where
  norm_smul_le := by exact norm_smul_le_block

/-- Coordinate evaluation functional on `BlockSpace` is continuous with norm at most
$(1 - 2^{1/p' - 1/q'})^{-1}$. -/
def evalCLM (m : ℤ) : BlockSpace p' q' r' →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x m
      map_add' := by intro _ _; rfl
      map_smul' := by intro _ _; rfl }
    ((1 - (2 : ℝ) ^ (p'⁻¹.toReal - q'⁻¹.toReal))⁻¹)
    (fun x ↦ norm_apply_le_norm x m)

/-- Coordinate evaluation formula `evalCLM m x = x m`. -/
@[simp, grind =]
theorem evalCLM_apply (m : ℤ) (x : BlockSpace p' q' r') : evalCLM m x = x m := rfl

/-- Norm bound for coordinate evaluation on `BlockSpace`. -/
theorem norm_evalCLM_le (m : ℤ) :
    ‖evalCLM (p' := p') (q' := q') (r' := r') m‖ ≤
      (1 - (2 : ℝ) ^ (p'⁻¹.toReal - q'⁻¹.toReal))⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_pos.mpr (one_sub_blockRatio_pos p' q')).le _

private theorem exists_decomp_of_summable_family {κ : Type*}
    (lam : κ → lp (fun _ : ℕ × ℤ ↦ ℝ) r') (a : κ → ℕ × ℤ → ℤ → ℝ)
    (ha : ∀ n jk, IsDyadicBlock p' q' jk.1 jk.2 (a n jk))
    (hlam : Summable fun n ↦ ‖lam n‖)
    (gfun : ℤ → ℝ)
    (hg : ∀ m : ℤ, HasSum (fun n : κ ↦ ∑' jk : ℕ × ℤ, lam n jk * a n jk m) (gfun m)) :
    ∃ (nu : lp (fun _ : ℕ × ℤ ↦ ℝ) r') (c : ℕ × ℤ → ℤ → ℝ),
      IsBlockDecomposition p' q' r' gfun nu c ∧ ‖nu‖ ≤ ∑' n : κ, ‖lam n‖ := by
  classical
  have hr0 : r' ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r')).ne'
  let absLp : κ → lp (fun _ : ℕ × ℤ ↦ ℝ) r' := fun n ↦
    ⟨fun jk ↦ |lam n jk|, (lp.memℓp (lam n)).mono' fun jk ↦ by simp [Real.norm_eq_abs]⟩
  have habs_norm : ∀ n : κ, ‖absLp n‖ ≤ ‖lam n‖ := fun n ↦
    lp.norm_mono hr0 fun jk ↦ by simp [absLp, Real.norm_eq_abs]
  have hsum_abs_lam : Summable absLp :=
    Summable.of_norm (hlam.of_nonneg_of_le (fun _ ↦ norm_nonneg _) habs_norm)
  let nu : lp (fun _ : ℕ × ℤ ↦ ℝ) r' := ∑' n : κ, absLp n
  have hnu_apply : ∀ jk : ℕ × ℤ, nu jk = ∑' n : κ, |lam n jk| := by
    intro jk
    have heval := hsum_abs_lam.hasSum.map (lp.evalCLM ℝ (fun _ : ℕ × ℤ ↦ ℝ) r' jk)
      (lp.evalCLM ℝ (fun _ : ℕ × ℤ ↦ ℝ) r' jk).continuous
    change (lp.evalCLM ℝ (fun _ : ℕ × ℤ ↦ ℝ) r' jk) nu = ∑' n : κ, |lam n jk|
    rw [← heval.tsum_eq]
    rfl
  have hsum_abs_jk : ∀ jk : ℕ × ℤ, Summable (fun n : κ ↦ |lam n jk|) :=
    fun jk ↦ (lp.evalCLM ℝ _ r' jk).summable hsum_abs_lam
  let slice : ∀ jk : ℕ × ℤ, lp (fun _ : dyadicInterval jk.1 jk.2 ↦ ℝ) p' :=
    fun jk ↦ ∑' n : κ, lam n jk • localLpSlice p' jk.1 jk.2 (a n jk)
  have hslice_summable : ∀ jk : ℕ × ℤ,
      Summable (fun n : κ ↦ ‖lam n jk • localLpSlice p' jk.1 jk.2 (a n jk)‖) := by
    intro jk
    refine ((hsum_abs_jk jk).mul_right
      (((dyadicInterval jk.1 jk.2).card : ℝ) ^ (p'⁻¹.toReal - q'⁻¹.toReal))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (ha n jk).2 (abs_nonneg _)
  have hslice_norm : ∀ jk : ℕ × ℤ,
      ‖slice jk‖ ≤ nu jk * ((dyadicInterval jk.1 jk.2).card : ℝ) ^ (p'⁻¹.toReal - q'⁻¹.toReal) := by
    intro jk
    have hs := hslice_summable jk
    calc ‖slice jk‖
        ≤ ∑' n : κ, ‖lam n jk • localLpSlice p' jk.1 jk.2 (a n jk)‖ :=
            norm_tsum_le_tsum_norm hs
      _ ≤ ∑' n : κ, |lam n jk| *
            ((dyadicInterval jk.1 jk.2).card : ℝ) ^ (p'⁻¹.toReal - q'⁻¹.toReal) :=
            hs.tsum_le_tsum (fun n ↦ by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (ha n jk).2 (abs_nonneg _))
              ((hsum_abs_jk jk).mul_right _)
      _ = nu jk * ((dyadicInterval jk.1 jk.2).card : ℝ) ^ (p'⁻¹.toReal - q'⁻¹.toReal) := by
            rw [tsum_mul_right, hnu_apply]
  let c : ℕ × ℤ → ℤ → ℝ := fun jk m ↦
    if nu jk = 0 then 0 else
      if hm : m ∈ dyadicInterval jk.1 jk.2 then (nu jk)⁻¹ * slice jk ⟨m, hm⟩ else 0
  have hc_block : ∀ jk : ℕ × ℤ, IsDyadicBlock p' q' jk.1 jk.2 (c jk) := by
    intro jk
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · dsimp only [c]
      by_cases h0 : nu jk = 0
      · rw [ite_eq_left h0]
      · rw [ite_eq_right h0, dite_eq_right hm]
    · by_cases h0 : nu jk = 0
      · have hc_zero : c jk = 0 := by ext m; dsimp [c]; simp [h0]
        rw [hc_zero, localLpSlice_zero, lp.norm_zero]
        exact Real.rpow_nonneg (Nat.cast_nonneg _) _
      · have hnu_pos : 0 < nu jk := by
          have hnn : 0 ≤ nu jk := by
            rw [hnu_apply]; exact tsum_nonneg fun _ ↦ abs_nonneg _
          exact lt_of_le_of_ne hnn (Ne.symm h0)
        have hloc : localLpSlice p' jk.1 jk.2 (c jk) = (nu jk)⁻¹ • slice jk := by
          ext ⟨m, hm⟩
          change c jk m = ((nu jk)⁻¹ • slice jk) ⟨m, hm⟩
          dsimp only [c]
          rw [ite_eq_right h0, dite_eq_left hm]
          rfl
        rw [hloc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnu_pos)]
        calc (nu jk)⁻¹ * ‖slice jk‖
            ≤ (nu jk)⁻¹ *
                (nu jk * ((dyadicInterval jk.1 jk.2).card : ℝ) ^ (p'⁻¹.toReal - q'⁻¹.toReal)) :=
                mul_le_mul_of_nonneg_left (hslice_norm jk) (inv_pos.mpr hnu_pos).le
          _ = ((dyadicInterval jk.1 jk.2).card : ℝ) ^ (p'⁻¹.toReal - q'⁻¹.toReal) := by
                field_simp [hnu_pos.ne']
  have hc_term : ∀ jk : ℕ × ℤ, ∀ m : ℤ,
      nu jk * c jk m = ∑' n : κ, lam n jk * a n jk m := by
    intro jk m
    by_cases hm : m ∈ dyadicInterval jk.1 jk.2
    · by_cases h0 : nu jk = 0
      · have hzero : ∀ n : κ, lam n jk = 0 := by
          intro n
          have hle : |lam n jk| ≤ nu jk := by
            rw [hnu_apply]
            exact (hsum_abs_jk jk).le_tsum n (fun _ _ ↦ abs_nonneg _)
          rw [h0, abs_nonpos_iff] at hle
          exact hle
        dsimp only [c]; rw [ite_eq_left h0]; simp [h0, hzero]
      · dsimp only [c]; rw [ite_eq_right h0, dite_eq_left hm]
        rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
        have hev := (Summable.of_norm (hslice_summable jk)).hasSum.map
          (lp.evalCLM ℝ (fun _ : dyadicInterval jk.1 jk.2 ↦ ℝ) p' ⟨m, hm⟩)
          (lp.evalCLM ℝ (fun _ : dyadicInterval jk.1 jk.2 ↦ ℝ) p' ⟨m, hm⟩).continuous
        exact hev.tsum_eq.symm.trans (tsum_congr fun n ↦ by
          change (lam n jk • localLpSlice p' jk.1 jk.2 (a n jk)) ⟨m, hm⟩ = lam n jk * a n jk m
          rfl)
    · have hzero : ∀ n : κ, a n jk m = 0 := fun n ↦ (ha n jk).1 m hm
      have hczero : c jk m = 0 := hc_block jk |>.1 m hm
      simp [hczero, hzero]
  have hhasSum : ∀ m : ℤ, HasSum (fun jk : ℕ × ℤ ↦ nu jk * c jk m) (gfun m) := by
    intro m
    have habs : Summable (fun p : κ × (ℕ × ℤ) ↦ |lam p.1 p.2 * a p.1 p.2 m|) := by
      rw [summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)]
      refine ⟨fun n ↦ (summable_block_series (lam n) (ha n) m).1, ?_⟩
      set C : ℝ := (1 - (2 : ℝ) ^ (p'⁻¹.toReal - q'⁻¹.toReal))⁻¹
      refine (hlam.mul_left C).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _)
        fun n ↦ (summable_block_series (lam n) (ha n) m).2
    have hprod : Summable (fun p : κ × (ℕ × ℤ) ↦ lam p.1 p.2 * a p.1 p.2 m) :=
      Summable.of_norm habs
    let F : κ → (ℕ × ℤ) → ℝ := fun n jk ↦ lam n jk * a n jk m
    have hswap : (∑' jk : ℕ × ℤ, ∑' n : κ, F n jk) = ∑' n : κ, ∑' jk : ℕ × ℤ, F n jk :=
      hprod.tsum_comm' (fun n ↦ hprod.prod_factor n) (fun jk ↦ hprod.prod_symm.prod_factor jk)
    have hsum_jk : Summable (fun jk : ℕ × ℤ ↦ nu jk * c jk m) :=
      Summable.of_norm (summable_block_series nu hc_block m).1
    refine hsum_jk.hasSum_iff.mpr ?_
    change (∑' jk : ℕ × ℤ, nu jk * c jk m) = gfun m
    rw [tsum_congr fun jk ↦ hc_term jk m]
    change (∑' jk : ℕ × ℤ, ∑' n : κ, F n jk) = gfun m
    rw [hswap]
    exact (hg m).tsum_eq
  have hnu_le : ‖nu‖ ≤ ∑' n : κ, ‖lam n‖ := by
    have hnorm_abs : Summable (fun n : κ ↦ ‖absLp n‖) :=
      hlam.of_nonneg_of_le (fun _ ↦ norm_nonneg _) habs_norm
    exact (norm_tsum_le_tsum_norm hnorm_abs).trans (hnorm_abs.tsum_le_tsum habs_norm hlam)
  exact ⟨nu, c, ⟨hc_block, hhasSum⟩, hnu_le⟩

private theorem block_hasSum_of_summable_decomp {ι : Type*} (f : ι → BlockSpace p' q' r')
    {lam : ι → lp (fun _ : ℕ × ℤ ↦ ℝ) r'} {a : ι → ℕ × ℤ → ℤ → ℝ}
    (hf : ∀ n, IsBlockDecomposition p' q' r' (f n) (lam n) (a n))
    (hlam : Summable fun n ↦ ‖lam n‖) :
    ∃ x : BlockSpace p' q' r',
      HasSum f x ∧ ∀ m : ℤ, HasSum (fun n ↦ f n m) (x m) := by
  have ha_blk : ∀ n jk, IsDyadicBlock p' q' jk.1 jk.2 (a n jk) := fun n jk ↦ (hf n).1 jk
  have hsum_fn : ∀ m : ℤ, Summable (fun n : ι ↦ f n m) := by
    intro m
    refine Summable.of_norm ?_
    set C : ℝ := (1 - (2 : ℝ) ^ (p'⁻¹.toReal - q'⁻¹.toReal))⁻¹
    refine (hlam.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [Real.norm_eq_abs]
    have hbd := summable_block_series (lam n) (hf n).1 m
    have hnorm_sum : Summable (fun jk : ℕ × ℤ ↦ ‖lam n jk * a n jk m‖) := by
      simpa only [Real.norm_eq_abs] using hbd.1
    have hxm : |f n m| ≤ ∑' jk : ℕ × ℤ, |lam n jk * a n jk m| := by
      rw [← ((hf n).2 m).tsum_eq]
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
    exact hxm.trans hbd.2
  let xfun : ℤ → ℝ := fun m ↦ ∑' n : ι, f n m
  have hg_main : ∀ m : ℤ, HasSum (fun n : ι ↦ ∑' jk : ℕ × ℤ, lam n jk * a n jk m) (xfun m) := by
    intro m
    refine (hsum_fn m).hasSum.congr_fun fun n ↦ ?_
    exact ((hf n).2 m).tsum_eq
  obtain ⟨nu, c, hdec_x, _⟩ := exists_decomp_of_summable_family lam a ha_blk hlam xfun hg_main
  let x : BlockSpace p' q' r' := ⟨xfun, nu, c, hdec_x⟩
  refine ⟨x, ?_, fun m ↦ (hsum_fn m).hasSum⟩
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  have htail_bound : ∀ s : Finset ι,
      ‖(∑ n ∈ s, f n) - x‖ ≤ ∑' n : {n : ι // n ∉ s}, ‖lam n‖ := by
    intro s
    have hg_tail : ∀ m : ℤ,
        HasSum (fun n : {n : ι // n ∉ s} ↦ ∑' jk : ℕ × ℤ, lam n.1 jk * a n.1 jk m)
          (x m - (∑ n ∈ s, f n) m) := by
      intro m
      have hsplit : (∑ n ∈ s, f n m) + ∑' n : {n : ι // n ∉ s}, f n m = x m :=
        (hsum_fn m).sum_add_tsum_compl (s := s)
      have hsub : HasSum (fun n : {n : ι // n ∉ s} ↦ f n.1 m) (x m - (∑ n ∈ s, f n) m) := by
        have hs := ((hsum_fn m).subtype fun n : ι ↦ n ∉ s).hasSum
        have heq : ∑' n : {n : ι // n ∉ s}, f n.1 m = x m - (∑ n ∈ s, f n) m := by
          rw [← hsplit, sum_apply, add_sub_cancel_left]
        exact heq ▸ hs
      refine hsub.congr_fun fun n ↦ ((hf n.1).2 m).tsum_eq
    obtain ⟨nuS, cS, hdecS, hnuS_le⟩ := exists_decomp_of_summable_family
      (fun n : {n : ι // n ∉ s} ↦ lam n.1) (fun n : {n : ι // n ∉ s} ↦ a n.1)
      (fun n jk ↦ ha_blk n.1 jk) (hlam.subtype _) (⇑(x - ∑ n ∈ s, f n)) hg_tail
    calc ‖(∑ n ∈ s, f n) - x‖ = ‖-(x - ∑ n ∈ s, f n)‖ := by rw [neg_sub]
      _ = ‖x - ∑ n ∈ s, f n‖ := norm_neg _
      _ ≤ ‖nuS‖ := norm_le_of_isBlockDecomposition hdecS
      _ ≤ ∑' n : {n : ι // n ∉ s}, ‖lam n.1‖ := hnuS_le
  have htail_zero : Tendsto (fun s : Finset ι ↦ ∑' n : {n : ι // n ∉ s}, ‖lam n‖) atTop (𝓝 0) :=
    tendsto_tsum_compl_atTop_zero (fun n ↦ ‖lam n‖)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) htail_bound htail_zero

instance instCompleteSpace : CompleteSpace (BlockSpace p' q' r') := by
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun u hu ↦ ?_
  have hdecomp : ∀ n : ℕ, ∃ (lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r') (a : ℕ × ℤ → ℤ → ℝ),
      IsBlockDecomposition p' q' r' (u n) lam a ∧ ‖lam‖ < ‖u n‖ + (1 / 2 : ℝ) ^ (n + 1) :=
    fun n ↦ exists_isBlockDecomposition_norm_lt (x := u n) (by positivity)
  choose lam a hdec hlt using hdecomp
  have hgeom : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) :=
    (summable_geometric_two).comp_injective Nat.succ_injective
  have hlam : Summable fun n : ℕ ↦ ‖lam n‖ :=
    (hu.add hgeom).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ (hlt n).le
  obtain ⟨x, hx, _⟩ := block_hasSum_of_summable_decomp u hdec hlam
  exact ⟨x, hx.tendsto_sum_nat⟩

end BanachStructure

end BlockSpace

end Papers.arxiv_2602_00322
