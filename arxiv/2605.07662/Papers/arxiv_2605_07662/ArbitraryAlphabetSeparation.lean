module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bardia Zadeh, George A. Constantinides,
   "Direction-Preserving Number Representations", arXiv:2605.07662 (v1),
   https://arxiv.org/abs/2605.07662v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07662.FloatingPointObstruction

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Topology.Order.Lattice

/-!
# Direction-Preserving Number Representations: Arbitrary Alphabet Separation

Formalization of the `m`-level cosine lower bound (Lemma `lem:block-hardy`), the arbitrary-alphabet
lower bound (`cor:arb-lower`), the superiority of arbitrary `2 ^ b`-element alphabets over canonical
`b`-bit floating-point alphabets for every `b ≥ 3` (Theorem `thm:main`), and the quantitative
4-bit separation remark (`rem:4-bit-prod-code-sep`) in Section VII and Appendix D of
`arXiv:2605.07662v1`.

For `m ≥ 1` and a slowly growing base `R_n → ∞` with `log R_n = o(log n)`, the sign-symmetric
geometric alphabet `A_{n,m} = {0} ∪ ±{1, R_n, ..., R_n^(m-1)}` satisfies
`2 * √m ≤ liminf_{n→∞} √(H_n) * α_n(A_{n,m})` via a coordinatewise scale-integration argument over
`[1/2, R_n^m]` against `dλ / λ^3`. Taking `m = 2^(b-1) - 1`, `R_n = log n`, and adjoining one
additional scalar gives `2 * √(2^(b-1) - 1) ≤ liminf_{n→∞} √(H_n) * cos w_{n,2^b}` for `b ≥ 2`.
Combining this with the floating-point normalized obstruction `cor:fp-obstruction` yields strict
normalized asymptotic separation for every `b ≥ 3`, and explicit constant-factor gap `≥ √(7 / 3)` at
`b = 4`.

## Main declarations

* `Papers.arxiv_2605_07662.blockPosAlphabet` and `Papers.arxiv_2605_07662.blockAlphabet`:
  geometric-progression positive levels `{1, R, ..., R^(m-1)}` and sign-symmetric `(2m+1)`-element
  alphabets `{0} ∪ ±B_{R,m}`.
* `Papers.arxiv_2605_07662.blockAlphabet_pointwise_lower_bound`,
  `Papers.arxiv_2605_07662.blockAlphabet_asymptotic_o_one`,
  `Papers.arxiv_2605_07662.blockAlphabet_liminf_lower_bound`, and
  `Papers.arxiv_2605_07662.blockAlphabet_cos_prodCovObj_liminf_lower_bound`: pointwise and
  asymptotic `m`-level cosine lower bounds (`lem:block-hardy`).
* `Papers.arxiv_2605_07662.arbitrary_alphabet_lower_bound`: `b`-bit arbitrary-alphabet normalized
  lower bound `2√(2^(b-1) - 1) ≤ liminf √(H_n) cos w_{n,2^b}` for `b ≥ 2` (`cor:arb-lower`).
* `Papers.arxiv_2605_07662.arbitrary_alphabet_superiority` and
  `Papers.arxiv_2605_07662.limsup_fpBestCovObj_lt_liminf_bestProdCovObj`: strict asymptotic
  separation between optimal arbitrary `2^b`-symbol product codes and `b`-bit floating-point codes
  for every `b ≥ 3` (`thm:main`).
* `Papers.arxiv_2605_07662.four_bit_prod_code_separation`: explicit 4-bit separation constants
  `2√7`, `√12`, and ratio bound `√(7 / 3)` (`rem:4-bit-prod-code-sep`).

## Source correspondence

* `arXiv:2605.07662v1`:
  - Appendix D: `blockPosAlphabet`, `blockAlphabet`,
    `blockAlphabet_pointwise_lower_bound`, `blockAlphabet_asymptotic_o_one`,
    `blockAlphabet_liminf_lower_bound`, `blockAlphabet_cos_prodCovObj_liminf_lower_bound`.
  - Section VII & Appendix D: `arbitrary_alphabet_lower_bound`.
  - Section VII: `arbitrary_alphabet_superiority`,
    `limsup_fpBestCovObj_lt_liminf_bestProdCovObj`.
  - Section VII: `four_bit_prod_code_separation`.

## Formalization Notes

None.
-/

public section

open scoped Asymptotics InnerProductSpace

namespace Papers.arxiv_2605_07662

/-! ### 1. Geometric-Progression Block Alphabets -/

section BlockAlphabet

/-- Positive geometric-progression levels `{1, R, R^2, ..., R^(m-1)}` for base `R : ℝ` and level
count `m : ℕ`. -/
noncomputable def blockPosAlphabet (R : ℝ) (m : ℕ) : Finset ℝ :=
  (Finset.range m).image (fun j : ℕ ↦ R ^ j)

/-- Definitional unfolding of `blockPosAlphabet`. -/
theorem blockPosAlphabet_def (R : ℝ) (m : ℕ) :
    blockPosAlphabet R m = (Finset.range m).image (fun j : ℕ ↦ R ^ j) := by
  rfl

/-- Sign-symmetric `(2m + 1)`-element geometric alphabet `{0} ∪ ±{1, R, ..., R^(m-1)}`. -/
noncomputable def blockAlphabet (R : ℝ) (m : ℕ) : Finset ℝ :=
  insert 0 (blockPosAlphabet R m ∪ (blockPosAlphabet R m).image Neg.neg)

/-- Definitional unfolding of `blockAlphabet`. -/
theorem blockAlphabet_def (R : ℝ) (m : ℕ) :
    blockAlphabet R m = insert 0 (blockPosAlphabet R m ∪ (blockPosAlphabet R m).image Neg.neg) := by
  rfl

/-- Membership characterization for `blockPosAlphabet R m`. -/
@[simp]
theorem mem_blockPosAlphabet {R : ℝ} {m : ℕ} {x : ℝ} :
    x ∈ blockPosAlphabet R m ↔ ∃ j < m, R ^ j = x := by
  simp [blockPosAlphabet_def]

/-- Membership characterization for `blockAlphabet R m`. -/
theorem mem_blockAlphabet {R : ℝ} {m : ℕ} {x : ℝ} :
    x ∈ blockAlphabet R m ↔ x = 0 ∨ x ∈ blockPosAlphabet R m ∨ -x ∈ blockPosAlphabet R m := by
  rw [blockAlphabet_def, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (rfl | hx | ⟨y, hy, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr (by simpa using hy))
  · rintro (rfl | hx | hx)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr ⟨-x, hx, neg_neg x⟩)

/-- Zero belongs to `blockAlphabet R m`. -/
@[simp]
theorem zero_mem_blockAlphabet (R : ℝ) (m : ℕ) : (0 : ℝ) ∈ blockAlphabet R m :=
  Finset.mem_insert_self 0 _

/-- Positive geometric levels belong to `blockAlphabet R m`. -/
theorem mem_blockAlphabet_of_mem_blockPosAlphabet {R : ℝ} {m : ℕ} {x : ℝ}
    (hx : x ∈ blockPosAlphabet R m) : x ∈ blockAlphabet R m :=
  mem_blockAlphabet.2 (Or.inr (Or.inl hx))

/-- `blockAlphabet R m` is closed under negation. -/
theorem neg_mem_blockAlphabet {R : ℝ} {m : ℕ} {x : ℝ} (hx : x ∈ blockAlphabet R m) :
    -x ∈ blockAlphabet R m := by
  rw [mem_blockAlphabet] at hx ⊢
  rcases hx with rfl | hx | hx
  · exact Or.inl neg_zero
  · exact Or.inr (Or.inr (by simpa using hx))
  · exact Or.inr (Or.inl hx)

/-- If `0 < R`, every element of `blockPosAlphabet R m` is strictly positive. -/
theorem blockPosAlphabet_pos {R : ℝ} (hR : 0 < R) {m : ℕ} {x : ℝ}
    (hx : x ∈ blockPosAlphabet R m) : 0 < x := by
  obtain ⟨j, _, rfl⟩ := mem_blockPosAlphabet.1 hx
  exact pow_pos hR j

/-- When `1 ≤ m`, `1` belongs to `blockPosAlphabet R m`. -/
theorem one_mem_blockPosAlphabet (R : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) ∈ blockPosAlphabet R m :=
  mem_blockPosAlphabet.2 ⟨0, hm, pow_zero R⟩

/-- For `1 < R`, `blockPosAlphabet R m` has cardinality `m`. -/
theorem blockPosAlphabet_card {R : ℝ} (hR : 1 < R) (m : ℕ) :
    (blockPosAlphabet R m).card = m := by
  rw [blockPosAlphabet_def, Finset.card_image_of_injective _ (pow_right_strictMono₀ hR).injective,
    Finset.card_range]

/-- For `1 < R`, `blockAlphabet R m` has cardinality `2 * m + 1`. -/
theorem blockAlphabet_card {R : ℝ} (hR : 1 < R) (m : ℕ) :
    (blockAlphabet R m).card = 2 * m + 1 := by
  rw [blockAlphabet_def]
  have hR_pos : 0 < R := lt_trans zero_lt_one hR
  have hdisj : Disjoint (blockPosAlphabet R m) ((blockPosAlphabet R m).image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    obtain ⟨y, hy, rfl⟩ := hx2
    have h1 : 0 < -y := blockPosAlphabet_pos hR_pos hx1
    have h2 : 0 < y := blockPosAlphabet_pos hR_pos hy
    linarith
  have h0_not : (0 : ℝ) ∉ blockPosAlphabet R m ∪ (blockPosAlphabet R m).image Neg.neg := by
    rw [Finset.mem_union, Finset.mem_image]
    rintro (h0 | ⟨y, hy, hy0⟩)
    · exact (blockPosAlphabet_pos hR_pos h0).ne' rfl
    · have hy_pos : 0 < y := blockPosAlphabet_pos hR_pos hy
      linarith
  rw [Finset.card_insert_of_notMem h0_not, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ neg_injective, blockPosAlphabet_card hR m]
  ring

/-- The minimum sign count of `blockAlphabet R m` is at most `m`. -/
theorem minSignCount_blockAlphabet_le {R : ℝ} (hR : 0 < R) (m : ℕ) :
    minSignCount (blockAlphabet R m) ≤ m := by
  have hsub : (blockAlphabet R m).filter (0 < ·) ⊆ blockPosAlphabet R m := by
    intro x hx
    rw [Finset.mem_filter, mem_blockAlphabet] at hx
    rcases hx.1 with rfl | hpos | hneg
    · exact False.elim (lt_irrefl 0 hx.2)
    · exact hpos
    · have hpos := blockPosAlphabet_pos hR hneg
      linarith [hx.2]
  have hpos_le : posSignCount (blockAlphabet R m) ≤ (blockPosAlphabet R m).card := by
    rw [posSignCount_def]
    exact Finset.card_le_card hsub
  have hcard_le : (blockPosAlphabet R m).card ≤ m := by
    rw [blockPosAlphabet_def]
    exact Finset.card_image_le.trans_eq (Finset.card_range m)
  exact (min_le_left _ _).trans (hpos_le.trans hcard_le)

end BlockAlphabet

/-! ### 2. Scale-Integration Lower Bound (`m`-Level Cosine Lower Bound) -/

section ScaleIntegration

private noncomputable def psiBlock (R : ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  (insert (0 : ℝ) (blockPosAlphabet R m)).sup' (Finset.insert_nonempty _ _)
    (fun b ↦ 2 * b * y - b ^ 2)

private lemma continuous_psiBlock (R : ℝ) (m : ℕ) : Continuous (psiBlock R m) := by
  unfold psiBlock
  refine Continuous.finset_sup'_apply (Finset.insert_nonempty 0 (blockPosAlphabet R m)) ?_
  intro b _
  exact (continuous_const.mul continuous_id).sub continuous_const

private lemma zero_le_psiBlock (R : ℝ) (m : ℕ) (y : ℝ) : 0 ≤ psiBlock R m y := by
  dsimp only [psiBlock]
  have hle := Finset.le_sup' (f := fun b : ℝ ↦ 2 * b * y - b ^ 2)
    (Finset.mem_insert_self (0 : ℝ) (blockPosAlphabet R m))
  simpa only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_self] using hle

private lemma le_psiBlock_of_lt {R : ℝ} {m j : ℕ} (hj : j < m) (y : ℝ) :
    2 * R ^ j * y - (R ^ j) ^ 2 ≤ psiBlock R m y :=
  Finset.le_sup' (f := fun b : ℝ ↦ 2 * b * y - b ^ 2)
    (Finset.mem_insert_of_mem (mem_blockPosAlphabet.2 ⟨j, hj, rfl⟩))

private lemma psiBlock_zero {R : ℝ} (hR : 0 < R) (m : ℕ) : psiBlock R m 0 = 0 := by
  refine le_antisymm ?_ (zero_le_psiBlock R m 0)
  refine Finset.sup'_le _ _ fun b hb ↦ ?_
  rcases Finset.mem_insert.1 hb with rfl | hb'
  · norm_num
  · have hb_pos := blockPosAlphabet_pos hR hb'
    nlinarith

private lemma sphericalMaxInner_blockAlphabet_nonneg {n : ℕ} (hn : 1 ≤ n)
    {R : ℝ} {m : ℕ} (hm : 1 ≤ m) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 ≤ InnerProductGeometry.sphericalMaxInner (prodDirSet n (blockAlphabet R m)) u := by
  let x : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦ if 0 ≤ (u : EuclideanSpace ℝ (Fin n)) i then (1 : ℝ) else -1)
  have hxA : ∀ i : Fin n, x i ∈ blockAlphabet R m := by
    intro i
    change (if 0 ≤ (u : EuclideanSpace ℝ (Fin n)) i then (1 : ℝ) else -1) ∈ blockAlphabet R m
    have h1 : (1 : ℝ) ∈ blockAlphabet R m :=
      mem_blockAlphabet_of_mem_blockPosAlphabet (one_mem_blockPosAlphabet R hm)
    split_ifs
    · exact h1
    · exact neg_mem_blockAlphabet h1
  have hx0 : x ≠ 0 := by
    intro h
    have h0 := congrArg (· ⟨0, hn⟩) h
    change (if 0 ≤ (u : EuclideanSpace ℝ (Fin n)) ⟨0, hn⟩ then (1 : ℝ) else -1) = 0 at h0
    split_ifs at h0 <;> norm_num at h0
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hc_mem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hxnorm.le),
      inv_mul_cancel₀ hxnorm.ne']
  let c : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨‖x‖⁻¹ • x, hc_mem⟩
  have hc : c ∈ prodDirSet n (blockAlphabet R m) := (mem_prodDirSet _ _ _).2 ⟨x, hxA, hx0, rfl⟩
  have hinner_nn : 0 ≤ ⟪(u : EuclideanSpace ℝ (Fin n)), (c : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
    change 0 ≤ ⟪(u : EuclideanSpace ℝ (Fin n)), ‖x‖⁻¹ • x⟫_ℝ
    rw [real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine mul_nonneg (inv_nonneg.2 hxnorm.le) (Finset.sum_nonneg fun i _ ↦ ?_)
    simp only [star_trivial]
    change 0 ≤ (if 0 ≤ (u : EuclideanSpace ℝ (Fin n)) i then (1 : ℝ) else -1) *
      (u : EuclideanSpace ℝ (Fin n)) i
    split_ifs with h
    · linarith
    · linarith [not_le.1 h]
  refine hinner_nn.trans ?_
  rw [InnerProductGeometry.sphericalMaxInner_def]
  refine le_csSup ⟨1, fun y hy ↦ ?_⟩
    (Set.mem_insert_of_mem (-1 : ℝ) (Set.mem_image_of_mem _ hc))
  rcases hy with rfl | ⟨d, _, rfl⟩
  · norm_num
  · have hbd := abs_real_inner_le_norm (u : EuclideanSpace ℝ (Fin n))
      (d : EuclideanSpace ℝ (Fin n))
    rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere d, mul_one] at hbd
    exact (le_abs_self _).trans hbd

private lemma sum_psiBlock_le {n : ℕ} {R : ℝ} {m : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {lam : ℝ} (hlam : 0 < lam) :
    ∑ i : Fin n, psiBlock R m (lam * |(u : EuclideanSpace ℝ (Fin n)) i|) ≤
      lam ^ 2 *
        (InnerProductGeometry.sphericalMaxInner (prodDirSet n (blockAlphabet R m)) u) ^ 2 := by
  let M : ℝ := InnerProductGeometry.sphericalMaxInner (prodDirSet n (blockAlphabet R m)) u
  have hchoose : ∀ i : Fin n, ∃ b ∈ insert (0 : ℝ) (blockPosAlphabet R m),
      2 * b * (lam * |(u : EuclideanSpace ℝ (Fin n)) i|) - b ^ 2 =
        psiBlock R m (lam * |(u : EuclideanSpace ℝ (Fin n)) i|) := by
    intro i
    obtain ⟨b, hb, heq⟩ := Finset.exists_mem_eq_sup' (Finset.insert_nonempty (0 : ℝ)
      (blockPosAlphabet R m)) (fun b ↦ 2 * b * (lam * |(u : EuclideanSpace ℝ (Fin n)) i|) - b ^ 2)
    exact ⟨b, hb, heq.symm⟩
  choose b hbA hbeq using hchoose
  have hsum_eq : ∑ i : Fin n, psiBlock R m (lam * |(u : EuclideanSpace ℝ (Fin n)) i|) =
      ∑ i : Fin n, (2 * b i * (lam * |(u : EuclideanSpace ℝ (Fin n)) i|) - (b i) ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ (hbeq i).symm
  rw [hsum_eq]
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 b
  by_cases hx0 : x = 0
  · have hb0 : ∀ i : Fin n, b i = 0 := fun i ↦ congrArg (· i) hx0
    simp_rw [hb0]
    simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_self, Finset.sum_const_zero]
    positivity
  · let x' : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun i : Fin n ↦ if 0 ≤ (u : EuclideanSpace ℝ (Fin n)) i then b i else -b i)
    have hx'A : ∀ i : Fin n, x' i ∈ blockAlphabet R m := by
      intro i
      change (if 0 ≤ (u : EuclideanSpace ℝ (Fin n)) i then b i else -b i) ∈ blockAlphabet R m
      have hbi : b i ∈ blockAlphabet R m := by
        rcases Finset.mem_insert.1 (hbA i) with h0 | hpos
        · exact h0 ▸ zero_mem_blockAlphabet R m
        · exact mem_blockAlphabet_of_mem_blockPosAlphabet hpos
      split_ifs
      · exact hbi
      · exact neg_mem_blockAlphabet hbi
    have hx'norm_sq : ‖x'‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change |if 0 ≤ (u : EuclideanSpace ℝ (Fin n)) i then b i else -b i| ^ 2 = |b i| ^ 2
      split_ifs <;> simp
    have hx'norm : ‖x'‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg x') (norm_nonneg x)).1 hx'norm_sq
    have hx'0 : x' ≠ 0 := by
      rw [← norm_ne_zero_iff, hx'norm, norm_ne_zero_iff]
      exact hx0
    have hM_ge : -1 ≤ M := (InnerProductGeometry.sphericalMaxInner_mem_Icc _ _).1
    have hle_M := (sphericalMaxInner_prodDirSet_le_iff (blockAlphabet R m) u hM_ge).1
      le_rfl x' hx'A hx'0
    have hinner_eq : ⟪(u : EuclideanSpace ℝ (Fin n)), x'⟫_ℝ =
        ∑ i : Fin n, b i * |(u : EuclideanSpace ℝ (Fin n)) i| := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [star_trivial]
      change (if 0 ≤ (u : EuclideanSpace ℝ (Fin n)) i then b i else -b i) *
          (u : EuclideanSpace ℝ (Fin n)) i =
        b i * |(u : EuclideanSpace ℝ (Fin n)) i|
      split_ifs with h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg (lt_of_not_ge h)]
        ring
    have hsum_le : ∑ i : Fin n, b i * |(u : EuclideanSpace ℝ (Fin n)) i| ≤ M * ‖x‖ := by
      rw [← hinner_eq, ← hx'norm]
      exact (div_le_iff₀ (norm_pos_iff.2 hx'0)).1 hle_M
    have hsum_sq : ∑ i : Fin n, (b i) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    have hsum_lhs :
        ∑ i : Fin n, (2 * b i * (lam * |(u : EuclideanSpace ℝ (Fin n)) i|) - (b i) ^ 2) =
          2 * lam * (∑ i : Fin n, b i * |(u : EuclideanSpace ℝ (Fin n)) i|) -
            ∑ i : Fin n, (b i) ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    calc ∑ i : Fin n, (2 * b i * (lam * |(u : EuclideanSpace ℝ (Fin n)) i|) - (b i) ^ 2)
        = 2 * lam * (∑ i : Fin n, b i * |(u : EuclideanSpace ℝ (Fin n)) i|) -
            ∑ i : Fin n, (b i) ^ 2 := hsum_lhs
      _ ≤ 2 * lam * (M * ‖x‖) - ‖x‖ ^ 2 := by
          rw [hsum_sq]
          have h2lam : 0 ≤ 2 * lam := by positivity
          linarith [mul_le_mul_of_nonneg_left hsum_le h2lam]
      _ ≤ lam ^ 2 * M ^ 2 := by linarith [sq_nonneg (lam * M - ‖x‖)]

private lemma integral_two_t_sub_one_div_cube {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (2 * t - 1) / t ^ 3 =
      2 * (a⁻¹ - b⁻¹) - (a ^ (-2 : ℤ) - b ^ (-2 : ℤ)) / 2 := by
  have hpt : ∀ t : ℝ, (2 * t - 1) / t ^ 3 = 2 * t ^ (-2 : ℤ) - t ^ (-3 : ℤ) := by
    intro t
    by_cases ht : t = 0
    · simp [ht]
    · have h2 : t ^ (-2 : ℤ) = (t ^ 2)⁻¹ := zpow_neg t 2
      have h3 : t ^ (-3 : ℤ) = (t ^ 3)⁻¹ := zpow_neg t 3
      rw [h2, h3]
      field_simp [ht]
  simp_rw [hpt]
  have huIcc : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab, Set.mem_Icc]
    rintro ⟨ha0, _⟩
    linarith
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-2 : ℤ)) MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_id.zpow₀ (-2) fun t ht ↦ Or.inl ?_
    exact ne_of_mem_of_not_mem ht huIcc
  have hi3 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-3 : ℤ)) MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_id.zpow₀ (-3) fun t ht ↦ Or.inl ?_
    exact ne_of_mem_of_not_mem ht huIcc
  rw [intervalIntegral.integral_sub (hi2.const_mul 2) hi3, intervalIntegral.integral_const_mul]
  rw [integral_zpow (Or.inr ⟨by norm_num, huIcc⟩), integral_zpow (Or.inr ⟨by norm_num, huIcc⟩)]
  have h1 : b ^ ((-2 : ℤ) + 1) = b⁻¹ := by norm_num
  have h2 : a ^ ((-2 : ℤ) + 1) = a⁻¹ := by norm_num
  have h3 : ((-2 : ℤ) + 1 : ℝ) = -1 := by norm_num
  rw [h1, h2, h3, show (b ^ (-3 + 1 : ℤ) - a ^ (-3 + 1 : ℤ)) / ((-3 : ℤ) + 1 : ℝ) =
      (b ^ (-2 : ℤ) - a ^ (-2 : ℤ)) / (-2 : ℝ) by norm_num]
  ring

private noncomputable def blockEndpt (R : ℝ) (m j : ℕ) : ℝ :=
  if j < m then R ^ j / 2 else R ^ m

private lemma blockEndpt_zero {R : ℝ} {m : ℕ} (hm : 1 ≤ m) : blockEndpt R m 0 = 1 / 2 := by
  have hm0 : 0 < m := by omega
  simp [blockEndpt, hm0]

private lemma blockEndpt_le_succ {R : ℝ} (hR : 2 ≤ R) {m j : ℕ} (hj : j < m) :
    blockEndpt R m j ≤ blockEndpt R m (j + 1) := by
  have hR0 : 0 ≤ R := by linarith
  dsimp only [blockEndpt]
  simp only [hj, ↓reduceIte]
  split_ifs with hj1
  · rw [pow_succ]
    nlinarith [pow_nonneg hR0 j]
  · have hjm : j + 1 = m := by omega
    rw [← hjm, pow_succ]
    nlinarith [pow_nonneg hR0 j]

private lemma blockEndpt_pos {R : ℝ} (hR : 0 < R) (m j : ℕ) : 0 < blockEndpt R m j := by
  dsimp only [blockEndpt]
  split_ifs
  · exact div_pos (pow_pos hR j) two_pos
  · exact pow_pos hR m

private lemma integral_psiBlock_div_cube_ge {R : ℝ} (hR : 2 ≤ R) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * (2 - 4 / R) ≤ ∫ y in (1 / 2 : ℝ)..(R ^ m), psiBlock R m y / y ^ 3 := by
  have hR_pos : 0 < R := by linarith
  let f : ℝ → ℝ := fun y ↦ psiBlock R m y / y ^ 3
  have hf_int : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable f MeasureTheory.volume a b := by
    intro a b ha hab
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuous_psiBlock R m).continuousOn.div (continuous_pow 3).continuousOn fun y hy ↦ ?_
    rw [Set.uIcc_of_le hab, Set.mem_Icc] at hy
    exact pow_ne_zero 3 (by linarith)
  have hpiece : ∀ j : ℕ, j < m →
      2 - 4 / R ≤ ∫ y in (blockEndpt R m j)..(blockEndpt R m (j + 1)), f y := by
    intro j hj
    have ha_pos : 0 < blockEndpt R m j := blockEndpt_pos hR_pos m j
    have hab : blockEndpt R m j ≤ blockEndpt R m (j + 1) := blockEndpt_le_succ hR hj
    let rj : ℝ := R ^ j
    have hrj_pos : 0 < rj := pow_pos hR_pos j
    have hmono :
        ∫ y in (blockEndpt R m j)..(blockEndpt R m (j + 1)),
          (2 * rj * y - rj ^ 2) / y ^ 3 ≤
        ∫ y in (blockEndpt R m j)..(blockEndpt R m (j + 1)), f y := by
      have hg_int : IntervalIntegrable (fun y : ℝ ↦ (2 * rj * y - rj ^ 2) / y ^ 3)
          MeasureTheory.volume (blockEndpt R m j) (blockEndpt R m (j + 1)) := by
        refine ContinuousOn.intervalIntegrable ?_
        refine ((continuous_const.mul continuous_id).sub continuous_const).continuousOn.div
          (continuous_pow 3).continuousOn fun y hy ↦ ?_
        rw [Set.uIcc_of_le hab, Set.mem_Icc] at hy
        exact pow_ne_zero 3 (by linarith)
      refine intervalIntegral.integral_mono_on hab hg_int (hf_int _ _ ha_pos hab) fun y hy ↦ ?_
      rw [Set.mem_Icc] at hy
      have hy_pos : 0 < y := lt_of_lt_of_le ha_pos hy.1
      exact div_le_div_of_nonneg_right (le_psiBlock_of_lt hj y) (pow_nonneg hy_pos.le 3)
    have hpt_subst : ∀ t : ℝ, rj * ((2 * rj * (rj * t) - rj ^ 2) / (rj * t) ^ 3) =
        (2 * t - 1) / t ^ 3 := by
      intro t
      by_cases ht : t = 0
      · simp [ht]
      · field_simp [hrj_pos.ne', ht]
    have heval_ge : 2 - 4 / R ≤
        ∫ y in (blockEndpt R m j)..(blockEndpt R m (j + 1)), (2 * rj * y - rj ^ 2) / y ^ 3 := by
      by_cases hj1 : j + 1 < m
      · have he1 : blockEndpt R m j = rj * (1 / 2) := by
          simp [blockEndpt, hj, rj, div_eq_mul_inv]
        have he2 : blockEndpt R m (j + 1) = rj * (R / 2) := by
          simp [blockEndpt, hj1, rj, pow_succ, mul_div_assoc]
        rw [he1, he2, ← intervalIntegral.mul_integral_comp_mul_left,
          ← intervalIntegral.integral_const_mul]
        simp_rw [hpt_subst]
        rw [integral_two_t_sub_one_div_cube (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)]
        have hsq_half : (1 / 2 : ℝ) ^ (-2 : ℤ) = 4 := by norm_num
        have hsq_r2 : (R / 2 : ℝ) ^ (-2 : ℤ) = 4 / R ^ 2 := by
          rw [zpow_neg, zpow_ofNat, div_pow, inv_div]
          ring
        rw [hsq_half, hsq_r2, inv_div, inv_div]
        have h2 : 0 ≤ 2 / R ^ 2 := div_nonneg zero_le_two (sq_nonneg R)
        nlinarith [show (4 / R ^ 2 : ℝ) / 2 = 2 / R ^ 2 by ring,
          show (2 : ℝ) * (2 - 2 / R) - (4 - 4 / R ^ 2) / 2 = 2 - 4 / R + 2 / R ^ 2 by ring]
      · have hjm : j + 1 = m := by omega
        have he1 : blockEndpt R m j = rj * (1 / 2) := by
          simp [blockEndpt, hj, rj, div_eq_mul_inv]
        have he2 : blockEndpt R m (j + 1) = rj * R := by
          simp [blockEndpt, rj, ← hjm, pow_succ]
        rw [he1, he2, ← intervalIntegral.mul_integral_comp_mul_left,
          ← intervalIntegral.integral_const_mul]
        simp_rw [hpt_subst]
        rw [integral_two_t_sub_one_div_cube (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)]
        have hsq_half : (1 / 2 : ℝ) ^ (-2 : ℤ) = 4 := by norm_num
        have hsq_r : R ^ (-2 : ℤ) = 1 / R ^ 2 := by
          rw [zpow_neg, zpow_ofNat, one_div]
        rw [hsq_half, hsq_r, inv_div]
        have h1 : 0 ≤ 1 / (2 * R ^ 2) := by positivity
        have h2 : 2 / R ≤ 4 / R := by gcongr; norm_num
        linarith [show (4 - 1 / R ^ 2 : ℝ) / 2 = 2 - 1 / (2 * R ^ 2) by ring,
          show (2 : ℝ) * (2 - R⁻¹) - (4 - 1 / R ^ 2) / 2 =
            2 - 2 / R + 1 / (2 * R ^ 2) by rw [inv_eq_one_div]; ring]
    exact heval_ge.trans hmono
  have hsplit : ∀ k : ℕ, k ≤ m →
      ∑ j ∈ Finset.range k, ∫ y in (blockEndpt R m j)..(blockEndpt R m (j + 1)), f y =
        ∫ y in (blockEndpt R m 0)..(blockEndpt R m k), f y := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have h0k : blockEndpt R m 0 ≤ blockEndpt R m k := by
        clear ih
        induction k with
        | zero => exact le_rfl
        | succ t iht =>
          exact (iht (by omega)).trans (blockEndpt_le_succ hR (by omega))
      exact intervalIntegral.integral_add_adjacent_intervals
        (hf_int _ _ (blockEndpt_pos hR_pos m 0) h0k)
        (hf_int _ _ (blockEndpt_pos hR_pos m k) (blockEndpt_le_succ hR (by omega)))
  have hm_eq : blockEndpt R m m = R ^ m := by simp [blockEndpt]
  calc (m : ℝ) * (2 - 4 / R)
      = ∑ _j ∈ Finset.range m, (2 - 4 / R) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range m,
          ∫ y in (blockEndpt R m j)..(blockEndpt R m (j + 1)), f y :=
        Finset.sum_le_sum fun j hj ↦ hpiece j (Finset.mem_range.1 hj)
    _ = ∫ y in (1 / 2 : ℝ)..(R ^ m), f y := by
        rw [hsplit m le_rfl, blockEndpt_zero hm, hm_eq]

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Pointwise `m`-level scale-integration lower bound**: for `1 ≤ m`, `1 ≤ n`, `2 ≤ R`, and
`η ∈ (0, 1]`, the normalized cosine objective of `blockAlphabet R m` satisfies
`√((1 - η^2) * m * (2 - 4 / R) / log (2 * R^m * √n / η)) ≤ prodCosCovObj n (blockAlphabet R m)`. -/
theorem blockAlphabet_pointwise_lower_bound {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {R η : ℝ} (hR : 2 ≤ R) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    Real.sqrt (((1 - η ^ 2) * (m : ℝ) * (2 - 4 / R)) /
        Real.log (2 * R ^ m * Real.sqrt n / η)) ≤
      prodCosCovObj n (blockAlphabet R m) := by
  have hR_pos : 0 < R := by linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt_n_ge : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hRm_ge2 : 2 ≤ R ^ m := by
    calc (2 : ℝ) ≤ R := hR
      _ = R ^ 1 := (pow_one R).symm
      _ ≤ R ^ m := pow_le_pow_right₀ (by linarith) hm
  let lam0 : ℝ := 1 / 2
  let lam1 : ℝ := R ^ m * Real.sqrt n / η
  have hlam0_pos : 0 < lam0 := by norm_num
  have hlam1_ge2 : 2 ≤ lam1 := by
    have hnum : 2 ≤ R ^ m * Real.sqrt n := by nlinarith
    exact (le_div_iff₀ hη0).2 (by nlinarith)
  have hlam0_lt_lam1 : lam0 < lam1 := by dsimp only [lam0, lam1]; linarith
  have hratio_gt1 : 1 < lam1 / lam0 := by rw [one_lt_div hlam0_pos]; exact hlam0_lt_lam1
  have hratio_eq : lam1 / lam0 = 2 * R ^ m * Real.sqrt n / η := by
    dsimp only [lam0, lam1]
    ring
  have hlog_pos : 0 < Real.log (2 * R ^ m * Real.sqrt n / η) := by
    rw [← hratio_eq]
    exact Real.log_pos hratio_gt1
  rw [le_prodCosCovObj_iff hn]
  intro u
  let M : ℝ := InnerProductGeometry.sphericalMaxInner (prodDirSet n (blockAlphabet R m)) u
  have hM_nn : 0 ≤ M := sphericalMaxInner_blockAlphabet_nonneg hn hm u
  let s : Fin n → ℝ := fun i ↦ |(u : EuclideanSpace ℝ (Fin n)) i|
  have hs_sq_sum : ∑ i : Fin n, (s i) ^ 2 = 1 := by
    have hnorm := norm_eq_of_mem_sphere u
    have hsq : ‖(u : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [s, Real.norm_eq_abs] using hsq
  have hs_le1 : ∀ i : Fin n, s i ≤ 1 := by
    intro i
    have hle : (s i) ^ 2 ≤ ∑ j : Fin n, (s j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (s j)) (Finset.mem_univ i)
    rw [hs_sq_sum] at hle
    exact (abs_le.1 ((sq_le_one_iff_abs_le_one (s i)).1 hle)).2
  let fInt : Fin n → ℝ → ℝ := fun i lam ↦ psiBlock R m (lam * s i) / lam ^ 3
  have hfInt_cont : ∀ i : Fin n, IntervalIntegrable (fInt i) MeasureTheory.volume lam0 lam1 := by
    intro i
    refine ContinuousOn.intervalIntegrable ?_
    refine ((continuous_psiBlock R m).comp (continuous_id.mul continuous_const)).continuousOn.div
      (continuous_pow 3).continuousOn fun lam hlam ↦ ?_
    rw [Set.uIcc_of_le hlam0_lt_lam1.le, Set.mem_Icc] at hlam
    exact pow_ne_zero 3 (by linarith)
  have hsum_int_le : ∑ i : Fin n, (∫ lam in lam0..lam1, fInt i lam) ≤
      M ^ 2 * Real.log (lam1 / lam0) := by
    have hrhs_int : IntervalIntegrable (fun lam : ℝ ↦ M ^ 2 * lam⁻¹)
        MeasureTheory.volume lam0 lam1 := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul (continuousOn_id.inv₀ fun lam hlam ↦ ?_)
      rw [Set.uIcc_of_le hlam0_lt_lam1.le, Set.mem_Icc] at hlam
      dsimp only [id] at *
      linarith
    have hmono := intervalIntegral.integral_mono_on hlam0_lt_lam1.le
      (intervalIntegrable_finset_sum Finset.univ fun i _ ↦ hfInt_cont i) hrhs_int fun lam hlam ↦ ?_
    · rw [intervalIntegral.integral_finsetSum fun i _ ↦ hfInt_cont i,
        intervalIntegral.integral_const_mul,
        integral_inv_of_pos hlam0_pos (lt_trans hlam0_pos hlam0_lt_lam1)] at hmono
      exact hmono
    · rw [Set.mem_Icc] at hlam
      have hlam_pos : 0 < lam := lt_of_lt_of_le hlam0_pos hlam.1
      have hsum_psi := sum_psiBlock_le (R := R) (m := m) u hlam_pos
      have hpt : (∑ i : Fin n, fInt i lam) =
          (∑ i : Fin n, psiBlock R m (lam * s i)) / lam ^ 3 := by
        simp only [fInt, Finset.sum_div]
      rw [hpt, div_le_iff₀ (pow_pos hlam_pos 3)]
      calc ∑ i : Fin n, psiBlock R m (lam * s i)
          ≤ lam ^ 2 * M ^ 2 := hsum_psi
        _ = M ^ 2 * lam⁻¹ * lam ^ 3 := by field_simp [hlam_pos.ne']
  let G : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ η / Real.sqrt n ≤ s i)
  have hdrop : ∑ i ∈ G, (∫ lam in lam0..lam1, fInt i lam) ≤
      ∑ i : Fin n, (∫ lam in lam0..lam1, fInt i lam) := by
    refine Finset.sum_le_univ_sum_of_nonneg fun i ↦ ?_
    refine intervalIntegral.integral_nonneg hlam0_lt_lam1.le fun lam hlam ↦ ?_
    exact div_nonneg (zero_le_psiBlock R m _) (pow_nonneg (lt_of_lt_of_le hlam0_pos hlam.1).le 3)
  have hG_lower :
      (∑ i ∈ G, (s i) ^ 2) * (∫ y in (1 / 2 : ℝ)..(R ^ m), psiBlock R m y / y ^ 3) ≤
        ∑ i ∈ G, (∫ lam in lam0..lam1, fInt i lam) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi
    have hsi_pos : 0 < s i := lt_of_lt_of_le (div_pos hη0 (Real.sqrt_pos.2 hn_pos)) hi.2
    have hpt_subst : ∀ lam : ℝ, fInt i lam =
        (s i) ^ 2 * (s i * (psiBlock R m (s i * lam) / (s i * lam) ^ 3)) := by
      intro lam
      by_cases hlam : lam = 0
      · simp [fInt, hlam, psiBlock_zero hR_pos m]
      · dsimp only [fInt]
        rw [mul_comm lam (s i)]
        field_simp [hsi_pos.ne', hlam]
    have heq_int : ∫ lam in lam0..lam1, fInt i lam =
        (s i) ^ 2 * ∫ y in (s i * lam0)..(s i * lam1), psiBlock R m y / y ^ 3 := by
      simp_rw [hpt_subst]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      congr 1
      exact intervalIntegral.mul_integral_comp_mul_left
        (f := fun y : ℝ ↦ psiBlock R m y / y ^ 3) (a := lam0) (b := lam1) (s i)
    rw [heq_int]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (s i))
    have ha_le : s i * lam0 ≤ 1 / 2 := by
      dsimp only [lam0]
      nlinarith [hs_le1 i]
    have h_half_Rm : (1 / 2 : ℝ) ≤ R ^ m := by linarith
    have hb_ge : R ^ m ≤ s i * lam1 := by
      have h1 : R ^ m = (η / Real.sqrt n) * lam1 := by
        dsimp only [lam1]
        field_simp [hη0.ne', (Real.sqrt_pos.2 hn_pos).ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_right hi.2 (by positivity)
    have hcd_int : IntervalIntegrable (fun y : ℝ ↦ psiBlock R m y / y ^ 3)
        MeasureTheory.volume (s i * lam0) (s i * lam1) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (continuous_psiBlock R m).continuousOn.div (continuous_pow 3).continuousOn
        fun y hy ↦ ?_
      rw [Set.uIcc_of_le (ha_le.trans (h_half_Rm.trans hb_ge)), Set.mem_Icc] at hy
      have hy0 : 0 < s i * lam0 := mul_pos hsi_pos hlam0_pos
      exact pow_ne_zero 3 (by linarith)
    refine intervalIntegral.integral_mono_interval ha_le h_half_Rm hb_ge ?_ hcd_int
    refine (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦ ?_
    have hy0 : 0 < y := lt_trans (mul_pos hsi_pos hlam0_pos) hy.1
    exact div_nonneg (zero_le_psiBlock R m y) (pow_nonneg hy0.le 3)
  have hcomp_sum_le : ∑ i ∈ Finset.univ \ G, (s i) ^ 2 ≤ η ^ 2 := by
    have hterm : ∀ i ∈ Finset.univ \ G, (s i) ^ 2 ≤ η ^ 2 / n := by
      intro i hi
      simp only [G, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_le] at hi
      have hsq : (s i) ^ 2 ≤ (η / Real.sqrt n) ^ 2 := by
        have hsi_nn : 0 ≤ s i := abs_nonneg _
        nlinarith
      rw [div_pow, Real.sq_sqrt hn_pos.le] at hsq
      exact hsq
    have hcard : ((Finset.univ \ G).card : ℝ) ≤ n := by
      have hc : (Finset.univ \ G).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
      rw [Fintype.card_fin] at hc
      exact_mod_cast hc
    calc ∑ i ∈ Finset.univ \ G, (s i) ^ 2
        ≤ ∑ _i ∈ Finset.univ \ G, (η ^ 2 / n) := Finset.sum_le_sum hterm
      _ = ((Finset.univ \ G).card : ℝ) * (η ^ 2 / n) := by simp
      _ ≤ n * (η ^ 2 / n) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = η ^ 2 := mul_div_cancel₀ _ hn_pos.ne'
  have hG_sum_ge : 1 - η ^ 2 ≤ ∑ i ∈ G, (s i) ^ 2 := by
    have hsplit_sum := Finset.sum_sdiff (f := fun i : Fin n ↦ (s i) ^ 2) (Finset.subset_univ G)
    rw [hs_sq_sum] at hsplit_sum
    linarith
  have h1eta_nn : 0 ≤ 1 - η ^ 2 := by nlinarith
  have hmR_nn : 0 ≤ (m : ℝ) * (2 - 4 / R) := by
    have h24 : 0 ≤ 2 - 4 / R := by
      rw [sub_nonneg, div_le_iff₀ hR_pos]
      linarith
    positivity
  have hint_ge := integral_psiBlock_div_cube_ge hR hm
  have hprod_le :
      (1 - η ^ 2) * (m : ℝ) * (2 - 4 / R) ≤ M ^ 2 * Real.log (2 * R ^ m * Real.sqrt n / η) := by
    calc (1 - η ^ 2) * (m : ℝ) * (2 - 4 / R)
        = (1 - η ^ 2) * ((m : ℝ) * (2 - 4 / R)) := by ring
      _ ≤ (∑ i ∈ G, (s i) ^ 2) * ((m : ℝ) * (2 - 4 / R)) :=
          mul_le_mul_of_nonneg_right hG_sum_ge hmR_nn
      _ ≤ (∑ i ∈ G, (s i) ^ 2) *
            (∫ y in (1 / 2 : ℝ)..(R ^ m), psiBlock R m y / y ^ 3) :=
          mul_le_mul_of_nonneg_left hint_ge (Finset.sum_nonneg fun i _ ↦ sq_nonneg (s i))
      _ ≤ ∑ i ∈ G, (∫ lam in lam0..lam1, fInt i lam) := hG_lower
      _ ≤ ∑ i : Fin n, (∫ lam in lam0..lam1, fInt i lam) := hdrop
      _ ≤ M ^ 2 * Real.log (lam1 / lam0) := hsum_int_le
      _ = M ^ 2 * Real.log (2 * R ^ m * Real.sqrt n / η) := by rw [hratio_eq]
  change _ ≤ M
  rw [← Real.sqrt_sq hM_nn]
  refine Real.sqrt_le_sqrt ?_
  rw [div_le_iff₀ hlog_pos]
  exact hprod_le

private lemma tendsto_harmonicNum_div_log :
    Filter.Tendsto (fun n : ℕ ↦ harmonicNum n / Real.log (n : ℝ)) Filter.atTop (nhds 1) := by
  have hdiff := Real.tendsto_harmonic_sub_log
  have hlog_top : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hquot : Filter.Tendsto (fun n : ℕ ↦ ((harmonic n : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ))
      Filter.atTop (nhds 0) :=
    hdiff.div_atTop hlog_top
  have h1 : Filter.Tendsto
      (fun n : ℕ ↦ 1 + ((harmonic n : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ))
      Filter.atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add hquot
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hlog_top.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with n hn
  rw [harmonicNum_def]
  field_simp [hn.ne']
  ring

/-- **`m`-level cosine lower bound** (`o(1)` form): for `m ≥ 1`, `R_n → ∞`, and
`log R_n = o(log n)`, there exists `err = o(1)` such that eventually
`(2 * √m - err n) / √(harmonicNum n) ≤ prodCosCovObj n (blockAlphabet (R n) m)`. -/
theorem blockAlphabet_asymptotic_o_one {m : ℕ} (hm : 1 ≤ m) {R : ℕ → ℝ}
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hR_log : (fun n : ℕ ↦ Real.log (R n)) =o[Filter.atTop] fun n : ℕ ↦ Real.log (n : ℝ)) :
    ∃ err : ℕ → ℝ, err =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        (2 * Real.sqrt m - err n) / Real.sqrt (harmonicNum n) ≤
          prodCosCovObj n (blockAlphabet (R n) m) := by
  let hlog : ℕ → ℝ := fun n ↦ Real.log (n : ℝ)
  have hlog_top : Filter.Tendsto hlog Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let η : ℕ → ℝ := fun n ↦ (hlog n)⁻¹
  let C : ℕ → ℝ := fun n ↦ (1 - (η n) ^ 2) * (m : ℝ) * (2 - 4 / R n)
  let L : ℕ → ℝ := fun n ↦ Real.log (2 * (R n) ^ m * Real.sqrt n / η n)
  let lb : ℕ → ℝ := fun n ↦ Real.sqrt (harmonicNum n * (C n / L n))
  have hη_tend : Filter.Tendsto η Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_top |>.congr fun n ↦ one_div _
  have hC_tend : Filter.Tendsto C Filter.atTop (nhds (2 * (m : ℝ))) := by
    have h1 : Filter.Tendsto (fun n ↦ 1 - (η n) ^ 2) Filter.atTop (nhds (1 - (0 : ℝ) ^ 2)) :=
      tendsto_const_nhds.sub (hη_tend.pow 2)
    have h2 : Filter.Tendsto (fun n ↦ 2 - 4 / R n) Filter.atTop (nhds (2 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hR_top)
    have h1m : Filter.Tendsto (fun n ↦ (1 - (η n) ^ 2) * (m : ℝ))
        Filter.atTop (nhds ((1 - (0 : ℝ) ^ 2) * (m : ℝ))) :=
      h1.mul tendsto_const_nhds
    have hm_tend : Filter.Tendsto C Filter.atTop (nhds ((1 - (0 : ℝ) ^ 2) * (m : ℝ) * (2 - 0))) :=
      h1m.mul h2
    have hlim : (1 - (0 : ℝ) ^ 2) * (m : ℝ) * (2 - 0) = 2 * (m : ℝ) := by ring
    rwa [hlim] at hm_tend
  have hlog_R_div : Filter.Tendsto (fun n ↦ Real.log (R n) / hlog n) Filter.atTop (nhds 0) :=
    hR_log.tendsto_div_nhds_zero
  have hlog_log_div : Filter.Tendsto (fun n ↦ Real.log (hlog n) / hlog n) Filter.atTop (nhds 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hlog_top).tendsto_div_nhds_zero
  have hL_div_tend : Filter.Tendsto (fun n ↦ L n / hlog n) Filter.atTop (nhds (1 / 2)) := by
    have hsum_tend : Filter.Tendsto
        (fun n ↦ Real.log 2 / hlog n + (m : ℝ) * (Real.log (R n) / hlog n) + 1 / 2 +
          Real.log (hlog n) / hlog n)
        Filter.atTop (nhds (0 + (m : ℝ) * 0 + 1 / 2 + 0)) :=
      (((tendsto_const_nhds.div_atTop hlog_top).add
        (tendsto_const_nhds.mul hlog_R_div)).add tendsto_const_nhds).add hlog_log_div
    have h0_eq : (0 : ℝ) + (m : ℝ) * 0 + 1 / 2 + 0 = 1 / 2 := by ring
    rw [h0_eq] at hsum_tend
    refine hsum_tend.congr' ?_
    filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
      hR_top.eventually (Filter.eventually_ge_atTop (2 : ℝ)),
      Filter.eventually_ge_atTop 1] with n hn_log hn_R hn1
    have hlog_pos : 0 < hlog n := by linarith
    have hR_pos : 0 < R n := by linarith
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
    have hlog_sqrt : Real.log (Real.sqrt n) = 1 / 2 * hlog n := by
      have hsq : Real.log ((Real.sqrt n) ^ 2) = hlog n := by
        dsimp only [hlog]
        rw [Real.sq_sqrt hn_pos.le]
      rw [Real.log_pow] at hsq
      push_cast at hsq
      linarith
    have hL_eq : L n =
        Real.log 2 + (m : ℝ) * Real.log (R n) + 1 / 2 * hlog n + Real.log (hlog n) := by
      dsimp only [L, η]
      rw [div_inv_eq_mul, Real.log_mul (by positivity) hlog_pos.ne',
        Real.log_mul (by positivity) hsqrt_pos.ne',
        Real.log_mul (by norm_num) (pow_ne_zero m hR_pos.ne'), Real.log_pow, hlog_sqrt]
    rw [hL_eq]
    field_simp [hlog_pos.ne']
  have hH_div_L : Filter.Tendsto (fun n ↦ harmonicNum n / L n) Filter.atTop (nhds 2) := by
    have hdiv := tendsto_harmonicNum_div_log.div hL_div_tend (by norm_num : (1 / 2 : ℝ) ≠ 0)
    rw [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hn_log
    have hlog_pos : 0 < hlog n := by linarith
    dsimp only [Pi.div_apply, hlog] at hlog_pos ⊢
    field_simp [hlog_pos.ne']
  have hprod_tend : Filter.Tendsto (fun n ↦ harmonicNum n * (C n / L n))
      Filter.atTop (nhds (4 * (m : ℝ))) := by
    have hm_mul := hC_tend.mul hH_div_L
    rw [show 2 * (m : ℝ) * 2 = 4 * (m : ℝ) by ring] at hm_mul
    refine hm_mul.congr fun n ↦ by ring
  have hlb_tend : Filter.Tendsto lb Filter.atTop (nhds (2 * Real.sqrt m)) := by
    have hsqrt_tend := (Real.continuous_sqrt.continuousAt.tendsto).comp hprod_tend
    have heq : Real.sqrt (4 * (m : ℝ)) = 2 * Real.sqrt m := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [heq] at hsqrt_tend
    exact hsqrt_tend
  let err : ℕ → ℝ := fun n ↦ 2 * Real.sqrt m - lb n
  have herr_tend : Filter.Tendsto err Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto err Filter.atTop (nhds (2 * Real.sqrt m - 2 * Real.sqrt m)) :=
      (tendsto_const_nhds (x := 2 * Real.sqrt m)).sub hlb_tend
    rwa [sub_self] at hsub
  refine ⟨err, (Asymptotics.isLittleO_one_iff ℝ).2 herr_tend, ?_⟩
  filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
    hR_top.eventually (Filter.eventually_ge_atTop (2 : ℝ)),
    Filter.eventually_ge_atTop 2] with n hn_log hn_R hn2
  have hn1 : 1 ≤ n := by omega
  have hlog_pos : 0 < hlog n := by linarith
  have hη_pos : 0 < η n := inv_pos.2 hlog_pos
  have hη_le1 : η n ≤ 1 := inv_le_one_of_one_le₀ hn_log
  have hH_pos : 0 < harmonicNum n := harmonicNum_pos hn1
  have hsqrtH_pos : 0 < Real.sqrt (harmonicNum n) := Real.sqrt_pos.2 hH_pos
  have hpt := blockAlphabet_pointwise_lower_bound hm hn1 hn_R hη_pos hη_le1
  have herr_sub : 2 * Real.sqrt m - err n = lb n := by dsimp only [err]; ring
  rw [herr_sub, div_le_iff₀ hsqrtH_pos]
  calc lb n = Real.sqrt (harmonicNum n * (C n / L n)) := rfl
    _ = Real.sqrt (C n / L n) * Real.sqrt (harmonicNum n) := by
        rw [mul_comm, Real.sqrt_mul (by
          have hC_nn : 0 ≤ C n := by
            have h1 : 0 ≤ 1 - (η n) ^ 2 := by nlinarith
            have h2 : 0 ≤ 2 - 4 / R n := by
              rw [sub_nonneg, div_le_iff₀ (by linarith)]
              linarith
            positivity
          have hL_pos : 0 < L n := by
            dsimp only [L]
            refine Real.log_pos ?_
            have hRm2 : 2 ≤ (R n) ^ m := by
              calc (2 : ℝ) ≤ R n := hn_R
                _ = (R n) ^ 1 := (pow_one _).symm
                _ ≤ (R n) ^ m := pow_le_pow_right₀ (by linarith) hm
            have hsn1 : 1 ≤ Real.sqrt n := by
              rw [← Real.sqrt_one]
              exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
            have hnum : 2 ≤ (R n) ^ m * Real.sqrt n := by nlinarith
            exact (lt_div_iff₀ hη_pos).2 (by nlinarith)
          exact div_nonneg hC_nn hL_pos.le)]
    _ ≤ prodCosCovObj n (blockAlphabet (R n) m) * Real.sqrt (harmonicNum n) :=
        mul_le_mul_of_nonneg_right hpt hsqrtH_pos.le

/-- **`m`-level cosine lower bound** (`liminf` form): for `m ≥ 1`, `R_n → ∞`, and
`log R_n = o(log n)`, `2 * √m ≤ Filter.liminf (fun n ↦ √(harmonicNum n) * prodCosCovObj n
(blockAlphabet (R n) m)) Filter.atTop`. -/
theorem blockAlphabet_liminf_lower_bound {m : ℕ} (hm : 1 ≤ m) {R : ℕ → ℝ}
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hR_log : (fun n : ℕ ↦ Real.log (R n)) =o[Filter.atTop] fun n : ℕ ↦ Real.log (n : ℝ)) :
    2 * Real.sqrt m ≤
      Filter.liminf (fun n ↦ Real.sqrt (harmonicNum n) * prodCosCovObj n (blockAlphabet (R n) m))
        Filter.atTop := by
  obtain ⟨err, herr_o, hev⟩ := blockAlphabet_asymptotic_o_one hm hR_top hR_log
  have herr_tend : Filter.Tendsto err Filter.atTop (nhds 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).1 herr_o
  have hcob : Filter.atTop.IsCoboundedUnder (· ≥ ·)
      (fun n ↦ Real.sqrt (harmonicNum n) * prodCosCovObj n (blockAlphabet (R n) m)) := by
    refine ⟨2 * Real.sqrt m, fun b hb ↦ ?_⟩
    have hbd : ∀ᶠ n : ℕ in Filter.atTop,
        Real.sqrt (harmonicNum n) * prodCosCovObj n (blockAlphabet (R n) m) ≤ 2 * Real.sqrt m := by
      filter_upwards [hR_top.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
        Filter.eventually_ge_atTop 2] with n hn_R hn2
      have hn1 : 1 ≤ n := by omega
      have hH_pos : 0 < harmonicNum n := harmonicNum_pos hn1
      have hsqrtH_pos : 0 < Real.sqrt (harmonicNum n) := Real.sqrt_pos.2 hH_pos
      have hsc := sign_count_bound (blockAlphabet (R n) m) hn2
      have hcos_le : prodCosCovObj n (blockAlphabet (R n) m) ≤
          2 * Real.sqrt ((minSignCount (blockAlphabet (R n) m) : ℝ) / harmonicNum n) := by
        rw [← cos_prodCovObj_eq_prodCosCovObj hn1]
        have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
          (Real.arccos_nonneg _) (prodCovObj_le_pi hn1 _) hsc
        have hmin_nn : 0 ≤ min 1
            (2 * Real.sqrt ((minSignCount (blockAlphabet (R n) m) : ℝ) / harmonicNum n)) :=
          le_min zero_le_one (by positivity)
        rw [Real.cos_arccos (by linarith) (min_le_left _ _)] at hcos
        exact hcos.trans (min_le_right _ _)
      have hmin_le : minSignCount (blockAlphabet (R n) m) ≤ m :=
        minSignCount_blockAlphabet_le (by linarith) m
      have hcos_le_m : prodCosCovObj n (blockAlphabet (R n) m) ≤
          2 * Real.sqrt ((m : ℝ) / harmonicNum n) := by
        refine hcos_le.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two)
        exact div_le_div_of_nonneg_right (by exact_mod_cast hmin_le) hH_pos.le
      calc Real.sqrt (harmonicNum n) * prodCosCovObj n (blockAlphabet (R n) m)
          ≤ Real.sqrt (harmonicNum n) * (2 * Real.sqrt ((m : ℝ) / harmonicNum n)) :=
            mul_le_mul_of_nonneg_left hcos_le_m hsqrtH_pos.le
        _ = 2 * Real.sqrt m := by
            rw [Real.sqrt_div (Nat.cast_nonneg m), mul_left_comm,
              mul_div_cancel₀ _ hsqrtH_pos.ne']
    obtain ⟨n, hn1, hn2⟩ := (hbd.and hb).exists
    exact hn2.trans hn1
  by_contra! hlt
  let a : ℝ := (Filter.liminf
    (fun n ↦ Real.sqrt (harmonicNum n) * prodCosCovObj n (blockAlphabet (R n) m))
      Filter.atTop + 2 * Real.sqrt m) / 2
  have ha_gt : Filter.liminf
      (fun n ↦ Real.sqrt (harmonicNum n) * prodCosCovObj n (blockAlphabet (R n) m))
        Filter.atTop < a := by
    dsimp only [a]; linarith
  have hev_a : ∀ᶠ n : ℕ in Filter.atTop,
      a ≤ Real.sqrt (harmonicNum n) * prodCosCovObj n (blockAlphabet (R n) m) := by
    have hdiff_tend : Filter.Tendsto (fun n ↦ 2 * Real.sqrt m - err n)
        Filter.atTop (nhds (2 * Real.sqrt m)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := 2 * Real.sqrt m)).sub herr_tend
    have ha_lt : a < 2 * Real.sqrt m := by dsimp only [a]; linarith
    filter_upwards [hev, hdiff_tend.eventually (Ici_mem_nhds ha_lt),
      Filter.eventually_ge_atTop 1] with n hn_lb hn_a hn1
    have hsqrtH_pos : 0 < Real.sqrt (harmonicNum n) := Real.sqrt_pos.2 (harmonicNum_pos hn1)
    have hmul : 2 * Real.sqrt m - err n ≤
        Real.sqrt (harmonicNum n) * prodCosCovObj n (blockAlphabet (R n) m) := by
      rw [mul_comm (Real.sqrt (harmonicNum n))]
      exact (div_le_iff₀ hsqrtH_pos).1 hn_lb
    exact hn_a.trans hmul
  have hle : a ≤ Filter.liminf
      (fun n ↦ Real.sqrt (harmonicNum n) * prodCosCovObj n (blockAlphabet (R n) m))
        Filter.atTop :=
    Filter.le_liminf_of_le hcob hev_a
  linarith

/-- Equivalent `Real.cos (prodCovObj n (blockAlphabet (R n) m))` form of Lemma
`lem:block-hardy`. -/
theorem blockAlphabet_cos_prodCovObj_liminf_lower_bound {m : ℕ} (hm : 1 ≤ m) {R : ℕ → ℝ}
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hR_log : (fun n : ℕ ↦ Real.log (R n)) =o[Filter.atTop] fun n : ℕ ↦ Real.log (n : ℝ)) :
    2 * Real.sqrt m ≤
      Filter.liminf (fun n ↦ Real.sqrt (harmonicNum n) *
        Real.cos (prodCovObj n (blockAlphabet (R n) m))) Filter.atTop := by
  have hcongr : (fun n ↦ Real.sqrt (harmonicNum n) *
      Real.cos (prodCovObj n (blockAlphabet (R n) m))) =ᶠ[Filter.atTop]
      (fun n ↦ Real.sqrt (harmonicNum n) * prodCosCovObj n (blockAlphabet (R n) m)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [cos_prodCovObj_eq_prodCosCovObj hn]
  rw [Filter.liminf_congr hcongr]
  exact blockAlphabet_liminf_lower_bound hm hR_top hR_log

end ScaleIntegration

/-! ### 3. Arbitrary Alphabet Lower Bound and Standard-Format Separation -/

section Separation

/-- **Arbitrary-alphabet normalized lower bound**: for every bit-width `b ≥ 2`,
`2 * √((2 : ℝ) ^ (b - 1) - 1) ≤ Filter.liminf (fun n ↦ √(harmonicNum n) * Real.cos
(bestProdCovObj n (2 ^ b))) Filter.atTop`. -/
theorem arbitrary_alphabet_lower_bound {b : ℕ} (hb : 2 ≤ b) :
    2 * Real.sqrt ((2 : ℝ) ^ (b - 1) - 1) ≤
      Filter.liminf (fun n ↦ Real.sqrt (harmonicNum n) * Real.cos (bestProdCovObj n (2 ^ b)))
        Filter.atTop := by
  let m : ℕ := 2 ^ (b - 1) - 1
  have h2pow : 2 ≤ 2 ^ (b - 1) :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right two_pos (by omega))
  have hm : 1 ≤ m := by omega
  have hm_real : (m : ℝ) = (2 : ℝ) ^ (b - 1) - 1 := by
    dsimp only [m]
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ (b - 1)), Nat.cast_pow]
    norm_num
  rw [← hm_real]
  let R : ℕ → ℝ := fun n ↦ Real.log (n : ℝ)
  have hR_top : Filter.Tendsto R Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hR_log : (fun n : ℕ ↦ Real.log (R n)) =o[Filter.atTop] fun n : ℕ ↦ Real.log (n : ℝ) :=
    Real.isLittleO_log_id_atTop.comp_tendsto hR_top
  have hblock := blockAlphabet_liminf_lower_bound (m := m) hm hR_top hR_log
  have hmono : ∀ᶠ n : ℕ in Filter.atTop,
      Real.sqrt (harmonicNum n) * prodCosCovObj n (blockAlphabet (R n) m) ≤
        Real.sqrt (harmonicNum n) * Real.cos (bestProdCovObj n (2 ^ b)) := by
    filter_upwards [hR_top.eventually (Filter.eventually_ge_atTop (2 : ℝ)),
      Filter.eventually_ge_atTop 1] with n hn_R hn1
    let extra : ℝ := (R n) ^ m + 1
    have hextra_not : extra ∉ blockAlphabet (R n) m := by
      rw [mem_blockAlphabet]
      have hRm_pos : 0 < (R n) ^ m := pow_pos (by linarith) m
      rintro (h0 | hpos | hneg)
      · linarith
      · obtain ⟨j, hj, hj_eq⟩ := mem_blockPosAlphabet.1 hpos
        have hj_le : (R n) ^ j ≤ (R n) ^ m := pow_le_pow_right₀ (by linarith) hj.le
        dsimp only [extra] at hj_eq
        linarith
      · obtain ⟨j, _, hj_eq⟩ := mem_blockPosAlphabet.1 hneg
        have hj_pos : 0 < (R n) ^ j := pow_pos (by linarith) j
        dsimp only [extra] at hj_eq
        linarith
    let Atilde : Finset ℝ := insert extra (blockAlphabet (R n) m)
    have hcard_tilde : IsScalarAlphabet (2 ^ b) Atilde := by
      rw [isScalarAlphabet_iff]
      dsimp only [Atilde]
      rw [Finset.card_insert_of_notMem hextra_not, blockAlphabet_card (by linarith : 1 < R n) m]
      have hpow_b : 2 ^ b = 2 * 2 ^ (b - 1) := by
        rw [← Nat.sub_add_cancel (by omega : 1 ≤ b), pow_succ']
        simp
      omega
    have hsub : blockAlphabet (R n) m ⊆ Atilde := Finset.subset_insert _ _
    have hcos_le1 : prodCosCovObj n (blockAlphabet (R n) m) ≤ prodCosCovObj n Atilde :=
      prodCosCovObj_mono hn1 hsub
    have h2b_ge1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have hcos_le2 : prodCosCovObj n Atilde ≤ Real.cos (bestProdCovObj n (2 ^ b)) := by
      rw [cos_bestProdCovObj_eq_sSup hn1 h2b_ge1]
      refine le_csSup ⟨1, fun _ ⟨A, _, hr⟩ ↦ hr ▸ (prodCosCovObj_mem_Icc hn1 A).2⟩
        ⟨Atilde, hcard_tilde, rfl⟩
    exact mul_le_mul_of_nonneg_left (hcos_le1.trans hcos_le2) (Real.sqrt_nonneg _)
  have hbdd_best_upper : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n ↦ Real.sqrt (harmonicNum n) * Real.cos (bestProdCovObj n (2 ^ b))) := by
    refine ⟨2 * Real.sqrt ((2 ^ b / 2 : ℕ) : ℝ), Filter.eventually_map.2 ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
    have hn1 : 1 ≤ n := by omega
    have h2b_ge2 : 2 ≤ 2 ^ b := le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right two_pos hb)
    have hH_pos : 0 < harmonicNum n := harmonicNum_pos hn1
    have hsqrtH_pos : 0 < Real.sqrt (harmonicNum n) := Real.sqrt_pos.2 hH_pos
    have hq_lb := q_uniform_harmonic_bestProdCovObj h2b_ge2 hn2
    have hcos_le : Real.cos (bestProdCovObj n (2 ^ b)) ≤
        2 * Real.sqrt (((2 ^ b / 2 : ℕ) : ℝ) / harmonicNum n) := by
      have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
        (bestProdCovObj_le_pi hn1 (2 ^ b)) hq_lb
      have hmin_nn : 0 ≤ min 1
          (2 * Real.sqrt (((2 ^ b / 2 : ℕ) : ℝ) / harmonicNum n)) :=
        le_min zero_le_one (by positivity)
      rw [Real.cos_arccos (by linarith) (min_le_left _ _)] at hcos
      exact hcos.trans (min_le_right _ _)
    calc Real.sqrt (harmonicNum n) * Real.cos (bestProdCovObj n (2 ^ b))
        ≤ Real.sqrt (harmonicNum n) *
            (2 * Real.sqrt (((2 ^ b / 2 : ℕ) : ℝ) / harmonicNum n)) :=
          mul_le_mul_of_nonneg_left hcos_le hsqrtH_pos.le
      _ = 2 * Real.sqrt ((2 ^ b / 2 : ℕ) : ℝ) := by
          rw [Real.sqrt_div (Nat.cast_nonneg _), mul_left_comm, mul_div_cancel₀ _ hsqrtH_pos.ne']
  have hcob_best : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun n ↦ Real.sqrt (harmonicNum n) * Real.cos (bestProdCovObj n (2 ^ b))) :=
    hbdd_best_upper.isCoboundedUnder_ge
  have hbdd_block_lower : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n ↦ Real.sqrt (harmonicNum n) * prodCosCovObj n (blockAlphabet (R n) m)) := by
    refine ⟨0, Filter.eventually_map.2 ?_⟩
    filter_upwards [hR_top.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
      Filter.eventually_ge_atTop 2] with n hn_R hn2
    have hn1 : 1 ≤ n := by omega
    have hcos_nn : 0 ≤ prodCosCovObj n (blockAlphabet (R n) m) := by
      rw [← cos_prodCovObj_eq_prodCosCovObj hn1]
      refine Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [prodCovObj_nonneg hn1 (blockAlphabet (R n) m), Real.pi_pos], ?_⟩
      refine prodCovObj_le_pi_div_two_of_pos_neg hn1 ?_ ?_
      · exact ⟨1, mem_blockAlphabet_of_mem_blockPosAlphabet (one_mem_blockPosAlphabet _ hm),
          zero_lt_one⟩
      · exact ⟨-1, neg_mem_blockAlphabet
          (mem_blockAlphabet_of_mem_blockPosAlphabet (one_mem_blockPosAlphabet _ hm)),
          by norm_num⟩
    exact mul_nonneg (Real.sqrt_nonneg _) hcos_nn
  exact hblock.trans (Filter.liminf_le_liminf hmono hbdd_block_lower hcob_best)

/-- **Superiority of arbitrary alphabets over canonical floating-point formats**: for every
bit-width `b ≥ 3`,
`Filter.limsup (fun n ↦ √(harmonicNum n) * Real.cos (fpBestCovObj n b)) Filter.atTop ≤ 2 *
√(((2 : ℝ) ^ (b - 1) + 1) / 3) < 2 * √((2 : ℝ) ^ (b - 1) - 1) ≤ Filter.liminf (fun n ↦
√(harmonicNum n) * Real.cos (bestProdCovObj n (2 ^ b))) Filter.atTop`. -/
theorem arbitrary_alphabet_superiority {b : ℕ} (hb : 3 ≤ b) :
    Filter.limsup (fun n ↦ Real.sqrt (harmonicNum n) * Real.cos (fpBestCovObj n b)) Filter.atTop ≤
        2 * Real.sqrt (((2 : ℝ) ^ (b - 1) + 1) / 3) ∧
      2 * Real.sqrt (((2 : ℝ) ^ (b - 1) + 1) / 3) < 2 * Real.sqrt ((2 : ℝ) ^ (b - 1) - 1) ∧
      2 * Real.sqrt ((2 : ℝ) ^ (b - 1) - 1) ≤
        Filter.liminf (fun n ↦ Real.sqrt (harmonicNum n) * Real.cos (bestProdCovObj n (2 ^ b)))
          Filter.atTop := by
  have hb2 : 2 ≤ b := by omega
  have hfp := limsup_sqrt_harmonicNum_mul_cos_fpBestCovObj_le hb2
  have harb := arbitrary_alphabet_lower_bound hb2
  have h2pow : (4 : ℝ) ≤ (2 : ℝ) ^ (b - 1) := by
    have hnat : 4 ≤ 2 ^ (b - 1) :=
      le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right two_pos (by omega))
    exact_mod_cast hnat
  have hlt_in : ((2 : ℝ) ^ (b - 1) + 1) / 3 < (2 : ℝ) ^ (b - 1) - 1 := by linarith
  have hlt : 2 * Real.sqrt (((2 : ℝ) ^ (b - 1) + 1) / 3) < 2 * Real.sqrt ((2 : ℝ) ^ (b - 1) - 1) :=
    mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) hlt_in) two_pos
  exact ⟨hfp, hlt, harb⟩

/-- Direct strict normalized asymptotic separation between `fpBestCovObj n b` and
`bestProdCovObj n (2 ^ b)` for every `b ≥ 3`. -/
theorem limsup_fpBestCovObj_lt_liminf_bestProdCovObj {b : ℕ} (hb : 3 ≤ b) :
    Filter.limsup (fun n ↦ Real.sqrt (harmonicNum n) * Real.cos (fpBestCovObj n b)) Filter.atTop <
      Filter.liminf (fun n ↦ Real.sqrt (harmonicNum n) * Real.cos (bestProdCovObj n (2 ^ b)))
        Filter.atTop := by
  obtain ⟨hfp, hlt, harb⟩ := arbitrary_alphabet_superiority hb
  exact lt_of_le_of_lt hfp (lt_of_lt_of_le hlt harb)

/-- **The four-bit separation constants (`b = 4`)**:
`2√7 ≤ liminf √H_n cos w_{n,16}`, `limsup √H_n cos F^{fp}_{n,4} ≤ √12`,
`(2√7) / √12 = √(7 / 3)`, and `√(7 / 3) ≤ liminf / limsup`. -/
theorem four_bit_prod_code_separation :
    2 * Real.sqrt 7 ≤
        Filter.liminf (fun n ↦ Real.sqrt (harmonicNum n) * Real.cos (bestProdCovObj n 16))
          Filter.atTop ∧
      Filter.limsup (fun n ↦ Real.sqrt (harmonicNum n) * Real.cos (fpBestCovObj n 4))
          Filter.atTop ≤ Real.sqrt 12 ∧
      (2 * Real.sqrt 7) / Real.sqrt 12 = Real.sqrt (7 / 3) ∧
      Real.sqrt (7 / 3) ≤
        Filter.liminf (fun n ↦ Real.sqrt (harmonicNum n) * Real.cos (bestProdCovObj n 16))
            Filter.atTop /
          Filter.limsup (fun n ↦ Real.sqrt (harmonicNum n) * Real.cos (fpBestCovObj n 4))
            Filter.atTop := by
  obtain ⟨hfp, _, harb⟩ := arbitrary_alphabet_superiority (b := 4) (by omega)
  have harb4 : 2 * Real.sqrt 7 ≤
      Filter.liminf (fun n ↦ Real.sqrt (harmonicNum n) * Real.cos (bestProdCovObj n 16))
        Filter.atTop := by
    simpa only [show ((2 : ℝ) ^ (4 - 1) - 1) = 7 by norm_num, show (2 : ℕ) ^ 4 = 16 by norm_num]
      using harb
  have hfp4 : Filter.limsup (fun n ↦ Real.sqrt (harmonicNum n) * Real.cos (fpBestCovObj n 4))
      Filter.atTop ≤ Real.sqrt 12 := by
    have h12 : 2 * Real.sqrt (((2 : ℝ) ^ (4 - 1) + 1) / 3) = Real.sqrt 12 := by
      rw [show (((2 : ℝ) ^ (4 - 1) + 1) / 3) = 3 by norm_num,
        show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    rwa [← h12]
  have hratio : (2 * Real.sqrt 7) / Real.sqrt 12 = Real.sqrt (7 / 3) := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num), mul_div_mul_left _ _ two_ne_zero, Real.sqrt_div (by norm_num)]
  have hfp_pos : 0 < Filter.limsup (fun n ↦ Real.sqrt (harmonicNum n) * Real.cos (fpBestCovObj n 4))
      Filter.atTop := by
    let R : ℕ → ℝ := fun n ↦ Real.log (n : ℝ)
    have hR_top : Filter.Tendsto R Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hR_log : (fun n : ℕ ↦ Real.log (R n)) =o[Filter.atTop] fun n : ℕ ↦ Real.log (n : ℝ) :=
      Real.isLittleO_log_id_atTop.comp_tendsto hR_top
    have hmono1 : ∀ᶠ n : ℕ in Filter.atTop,
        Real.sqrt (harmonicNum n) * prodCosCovObj n (blockAlphabet (R n) 1) ≤
          Real.sqrt (harmonicNum n) * Real.cos (fpBestCovObj n 4) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
      have hsub1 : blockAlphabet (R n) 1 ⊆ fpAlphabet 1 (4 - 1 - 1) := by
        intro x hx
        rw [mem_blockAlphabet] at hx
        rcases hx with rfl | hx | hx
        · exact zero_mem_fpAlphabet 1 (4 - 1 - 1)
        · obtain ⟨j, hj, rfl⟩ := mem_blockPosAlphabet.1 hx
          have hj0 : j = 0 := by omega
          subst hj0
          rw [pow_zero]
          exact mem_fpAlphabet_of_mem_fpPosAlphabet (one_mem_fpPosAlphabet le_rfl (4 - 1 - 1))
        · obtain ⟨j, hj, hj_eq⟩ := mem_blockPosAlphabet.1 hx
          have hj0 : j = 0 := by omega
          subst hj0
          rw [pow_zero] at hj_eq
          have hx_eq : x = -1 := by linarith
          rw [hx_eq]
          exact neg_mem_fpAlphabet
            (mem_fpAlphabet_of_mem_fpPosAlphabet (one_mem_fpPosAlphabet le_rfl (4 - 1 - 1)))
      have hmem1 : (1 : ℕ) ∈ Finset.Icc 1 (4 - 1) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
      have hcos_le : prodCosCovObj n (blockAlphabet (R n) 1) ≤
          Real.cos (fpBestCovObj n 4) := by
        refine (prodCosCovObj_mono hn1 hsub1).trans ?_
        rw [cos_fpBestCovObj_eq_sup' hn1 (by omega)]
        exact Finset.le_sup' (f := fun e : ℕ ↦ prodCosCovObj n (fpAlphabet e (4 - 1 - e))) hmem1
      exact mul_le_mul_of_nonneg_left hcos_le (Real.sqrt_nonneg _)
    have hev2 : ∀ᶠ n : ℕ in Filter.atTop,
        (1 : ℝ) ≤ Real.sqrt (harmonicNum n) * prodCosCovObj n (blockAlphabet (R n) 1) := by
      obtain ⟨err, herr_o, hev⟩ := blockAlphabet_asymptotic_o_one (m := 1) le_rfl hR_top hR_log
      have herr_tend : Filter.Tendsto err Filter.atTop (nhds 0) :=
        (Asymptotics.isLittleO_one_iff ℝ).1 herr_o
      filter_upwards [hev, herr_tend.eventually (Iic_mem_nhds zero_lt_one),
        Filter.eventually_ge_atTop 1] with n hn_lb herr1 hn1
      have hsqrtH_pos : 0 < Real.sqrt (harmonicNum n) := Real.sqrt_pos.2 (harmonicNum_pos hn1)
      have hmul : 2 * Real.sqrt (1 : ℕ) - err n ≤
          Real.sqrt (harmonicNum n) * prodCosCovObj n (blockAlphabet (R n) 1) := by
        rw [mul_comm (Real.sqrt (harmonicNum n))]
        exact (div_le_iff₀ hsqrtH_pos).1 hn_lb
      rw [Nat.cast_one, Real.sqrt_one, mul_one] at hmul
      linarith
    have hev_fp1 : ∀ᶠ n : ℕ in Filter.atTop,
        (1 : ℝ) ≤ Real.sqrt (harmonicNum n) * Real.cos (fpBestCovObj n 4) := by
      filter_upwards [hev2, hmono1] with n h1 h2
      exact h1.trans h2
    have hbdd_fp : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun n ↦ Real.sqrt (harmonicNum n) * Real.cos (fpBestCovObj n 4)) :=
      ⟨2 * Real.sqrt (((2 : ℝ) ^ (4 - 1) + 1) / 3), Filter.eventually_map.2
        (Filter.eventually_atTop.2
          ⟨1, fun _ _ ↦ sqrt_harmonicNum_mul_cos_fpBestCovObj_le (b := 4) (by omega)⟩)⟩
    have hle1 : (1 : ℝ) ≤
        Filter.limsup (fun n ↦ Real.sqrt (harmonicNum n) * Real.cos (fpBestCovObj n 4))
          Filter.atTop := by
      refine Filter.le_limsup_of_le hbdd_fp fun b hb ↦ ?_
      obtain ⟨n, hn1, hn2⟩ := (hev_fp1.and hb).exists
      exact hn1.trans hn2
    exact lt_of_lt_of_le zero_lt_one hle1
  refine ⟨harb4, hfp4, hratio, ?_⟩
  rw [← hratio]
  exact div_le_div₀ (le_trans (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) harb4)
    harb4 hfp_pos hfp4

end Separation

end Papers.arxiv_2605_07662
