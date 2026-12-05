module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Bernoulli cylinder frame
   operators: filtration, Haar structure, and self-similarity", arXiv:2604.04257,
   https://arxiv.org/abs/2604.04257. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Papers.arxiv_2604_04257.CylinderFrame

/-!
# Weighted Haar Basis and Filtration Representation (`arxiv-2604.04257`)

Formalization of Section 4 of `arXiv:2604.04257` under standard Lean axioms for nonsymmetric
Bernoulli Cantor parameters `0 < p < 1`: the weighted sibling differences `weightedHaarVec p w`,
the normalized weighted Haar vectors `weightedHaarUnit p w` and infinite/finite-level systems,
finite-level orthogonal and orthonormal bases of `cantorFrameSubspace p m`, explicit matrix
coefficients of `cantorFrameOp p m`, tree-bandedness and uniqueness of `p = 1 / 2` for
diagonality, the filtration decomposition `K_m = ∑_{n=0}^m D_n E_n`, the structural support proof
of incomparable vanishing, and normalized orthonormal matrix entries.

## Main declarations

* `Papers.arxiv_2604_04257.cantorSqWeightParam`: squared branch-weight parameter
  `q = p ^ 2 + (1 - p) ^ 2`.
* `Papers.arxiv_2604_04257.weightedHaarVec`, `Papers.arxiv_2604_04257.weightedHaarUnit`,
  `Papers.arxiv_2604_04257.weightedHaarSystem`: weighted sibling differences `h_w^{(p)}`,
  unit vectors `e_w`, and the full tree-indexed family `{φ} ∪ {e_w}`.
* `Papers.arxiv_2604_04257.cantorWordsLt`, `Papers.arxiv_2604_04257.WeightedHaarIdx`,
  `Papers.arxiv_2604_04257.weightedHaarFiniteFamily`,
  `Papers.arxiv_2604_04257.weightedHaarFiniteUnit`,
  `Papers.arxiv_2604_04257.weightedHaarBasis`,
  `Papers.arxiv_2604_04257.weightedHaarOrthonormalBasis`: finite-level weighted Haar orthogonal
  and orthonormal bases of `ℱ_m`.
* `Papers.arxiv_2604_04257.inner_weightedHaarVec_cantorFrameOp_rootVector`,
  `Papers.arxiv_2604_04257.inner_weightedHaarVec_cantorFrameOp_self`,
  `Papers.arxiv_2604_04257.inner_weightedHaarVec_cantorFrameOp_of_incomparable`,
  `Papers.arxiv_2604_04257.inner_weightedHaarVec_cantorFrameOp_of_append_false_prefix`,
  `Papers.arxiv_2604_04257.inner_weightedHaarVec_cantorFrameOp_of_append_true_prefix`,
  `Papers.arxiv_2604_04257.weightedHaarFiniteUnit_cantorFrameOp_diag_iff`: finite-level matrix
  coefficients and uniqueness of `p = 1 / 2` for diagonality.
* `Papers.arxiv_2604_04257.cantorFrameOp_eq_sum_massOp_comp_condExp`: filtration representation
  `K_m = ∑_{n=0}^m D_n E_n`.
* `Papers.arxiv_2604_04257.inner_weightedHaarUnit_cantorFrameOp_of_incomparable`: structural
  proof of incomparable vanishing via conditional expectations and disjoint cylinder supports.
* `Papers.arxiv_2604_04257.weightedHaarBranchSign`,
  `Papers.arxiv_2604_04257.inner_rootVector_cantorFrameOp_rootVector`,
  `Papers.arxiv_2604_04257.inner_weightedHaarUnit_cantorFrameOp_rootVector`,
  `Papers.arxiv_2604_04257.inner_weightedHaarUnit_cantorFrameOp_self`,
  `Papers.arxiv_2604_04257.inner_weightedHaarUnit_cantorFrameOp_of_prefix_ne`: normalized
  orthonormal matrix entries of `K_m`.

## Source correspondence

* Source: `cantor.tex` (`arXiv:2604.04257`), Section 4:
  `thm:4-1` (`\eqref{eq:4-1}`--`\eqref{eq:4-5}`), `prop:4-3`, `cor:4-4` (`\eqref{eq:4-6}`),
  and `cor:4-5`.

## Formalization Notes

None.
-/

public section

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2604_04257

section PrefixAndParameters

private lemma prefix_or_prefix_of_prefix {u v t : List Bool} (hu : u <+: t) (hv : v <+: t) :
    u <+: v ∨ v <+: u := by
  induction u generalizing v t with
  | nil => exact Or.inl List.nil_prefix
  | cons a us ih =>
    cases v with
    | nil => exact Or.inr List.nil_prefix
    | cons b vs =>
      cases t with
      | nil => simp at hu
      | cons c ts =>
        rw [List.cons_prefix_cons] at hu hv
        rcases hu with ⟨rfl, hus⟩
        rcases hv with ⟨hb, hvs⟩
        subst hb
        rcases ih hus hvs with h | h
        · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, h⟩)

private lemma eq_of_prefix_of_prefix {u v : List Bool} (huv : u <+: v) (hvu : v <+: u) :
    u = v :=
  huv.eq_of_length (le_antisymm huv.length_le hvu.length_le)

/-- Every proper prefix `u` of `v` extends to `v` through either `u ++ [false]` or
`u ++ [true]`. -/
theorem append_false_prefix_or_append_true_prefix_of_prefix_ne {u v : List Bool}
    (h : u <+: v) (hne : u ≠ v) :
    u ++ [false] <+: v ∨ u ++ [true] <+: v := by
  rcases h with ⟨t, rfl⟩
  cases t with
  | nil => exact False.elim (hne (List.append_nil u).symm)
  | cons b ts =>
    cases b
    · exact Or.inl ⟨ts, by simp [List.append_assoc]⟩
    · exact Or.inr ⟨ts, by simp [List.append_assoc]⟩

/-- No word `v` can simultaneously begin with `u ++ [false]` and `u ++ [true]`. -/
theorem not_append_false_prefix_and_append_true_prefix (u v : List Bool) :
    ¬ (u ++ [false] <+: v ∧ u ++ [true] <+: v) := by
  rintro ⟨hf, ht⟩
  have hlen : (u ++ [false]).length = (u ++ [true]).length := by simp
  rcases prefix_or_prefix_of_prefix hf ht with h | h
  · have heq := h.eq_of_length hlen
    simp at heq
  · have heq := h.eq_of_length hlen.symm
    simp at heq

private lemma incomparable_append_children (w : List Bool) :
    ¬ w ++ [false] <+: w ++ [true] ∧ ¬ w ++ [true] <+: w ++ [false] := by
  constructor <;> intro h
  · exact not_append_false_prefix_and_append_true_prefix w (w ++ [true]) ⟨h, List.prefix_rfl⟩
  · exact not_append_false_prefix_and_append_true_prefix w (w ++ [false]) ⟨List.prefix_rfl, h⟩

/-- Finite binary words of length strictly less than `m`. -/
def cantorWordsLt (m : ℕ) : Finset (List Bool) :=
  (Finset.range m).biUnion cantorWordsOfLen

/-- Definitional formula for `cantorWordsLt`. -/
lemma cantorWordsLt_def (m : ℕ) :
    cantorWordsLt m = (Finset.range m).biUnion cantorWordsOfLen := by rfl

/-- Membership in `cantorWordsLt m` characterizes words of length strictly less than `m`. -/
@[simp]
theorem mem_cantorWordsLt {m : ℕ} {w : List Bool} :
    w ∈ cantorWordsLt m ↔ w.length < m := by
  simp [cantorWordsLt_def]

@[simp]
lemma cantorWordsLt_zero : cantorWordsLt 0 = ∅ := by
  ext w; simp

lemma cantorWordsLt_succ_eq_cantorWordsUpTo (m : ℕ) :
    cantorWordsLt (m + 1) = cantorWordsUpTo m := by
  ext w
  simp

/-- Cardinality of `cantorWordsLt m` equals `2 ^ m - 1`. -/
theorem card_cantorWordsLt (m : ℕ) : (cantorWordsLt m).card = 2 ^ m - 1 := by
  cases m with
  | zero => simp
  | succ n => rw [cantorWordsLt_succ_eq_cantorWordsUpTo, card_cantorWordsUpTo]

/-- Index type `Option (cantorWordsLt m)` for the level-`m` weighted Haar basis, where `none`
indexes the root vector `φ` and `some w` indexes words `w` with `w.length < m`. -/
abbrev WeightedHaarIdx (m : ℕ) : Type :=
  Option (cantorWordsLt m)

/-- There are `2 ^ m` indices in `WeightedHaarIdx m`. -/
theorem card_weightedHaarIdx (m : ℕ) : Fintype.card (WeightedHaarIdx m) = 2 ^ m := by
  rw [Fintype.card_option, Fintype.card_coe, card_cantorWordsLt]
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- Squared Bernoulli branch-weight parameter `q = p ^ 2 + (1 - p) ^ 2`. -/
noncomputable def cantorSqWeightParam (p : ℝ) : ℝ :=
  p ^ 2 + (1 - p) ^ 2

/-- Definitional formula for `cantorSqWeightParam`. -/
lemma cantorSqWeightParam_def (p : ℝ) :
    cantorSqWeightParam p = p ^ 2 + (1 - p) ^ 2 := by rfl

/-- Algebraic identity `1 - q = 2 p (1 - p)`. -/
theorem one_sub_cantorSqWeightParam (p : ℝ) :
    1 - cantorSqWeightParam p = 2 * p * (1 - p) := by
  rw [cantorSqWeightParam_def]
  ring

/-- `cantorSqWeightParam p` is strictly positive for every real `p`. -/
theorem cantorSqWeightParam_pos (p : ℝ) : 0 < cantorSqWeightParam p := by
  rw [cantorSqWeightParam_def]
  have h : p ^ 2 + (1 - p) ^ 2 = 2 * (p - 1 / 2) ^ 2 + 1 / 2 := by ring
  linarith [sq_nonneg (p - 1 / 2)]

/-- `cantorSqWeightParam p` is nonnegative for every real `p`. -/
theorem cantorSqWeightParam_nonneg (p : ℝ) : 0 ≤ cantorSqWeightParam p :=
  (cantorSqWeightParam_pos p).le

/-- For `0 < p < 1`, `cantorSqWeightParam p < 1`. -/
theorem cantorSqWeightParam_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    cantorSqWeightParam p < 1 := by
  have hpos : 0 < 1 - cantorSqWeightParam p := by
    rw [one_sub_cantorSqWeightParam]
    have hp1' : 0 < 1 - p := sub_pos.mpr hp1
    positivity
  linarith

lemma cantorSqWeightParam_half : cantorSqWeightParam (1 / 2) = 1 / 2 := by
  rw [cantorSqWeightParam_def]
  norm_num

/-- Sum of squared word weights over all descendants of `z` of length at most `m`. -/
theorem sum_cantorWordWeight_sq_descendants_upTo (p : ℝ) {m : ℕ} {z : List Bool}
    (hz : z.length ≤ m) :
    ∑ u ∈ (cantorWordsUpTo m).filter (fun u ↦ z <+: u), (cantorWordWeight p u) ^ 2 =
      (cantorWordWeight p z) ^ 2 *
        ∑ j ∈ Finset.range (m - z.length + 1), (cantorSqWeightParam p) ^ j := by
  have hsplit : ∑ u ∈ (cantorWordsUpTo m).filter (fun u ↦ z <+: u), (cantorWordWeight p u) ^ 2 =
      ∑ n ∈ Finset.range (m + 1),
        ∑ u ∈ (cantorWordsOfLen n).filter (fun u ↦ z <+: u), (cantorWordWeight p u) ^ 2 := by
    simp_rw [Finset.sum_filter]
    exact sum_cantorWordsUpTo_eq_sum_range m _
  rw [hsplit]
  have hrange : m + 1 = z.length + (m - z.length + 1) := by omega
  rw [hrange, Finset.sum_range_add]
  have hlow : ∑ n ∈ Finset.range z.length,
      ∑ u ∈ (cantorWordsOfLen n).filter (fun u ↦ z <+: u), (cantorWordWeight p u) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ Finset.sum_eq_zero fun u hu ↦ ?_
    rw [Finset.mem_range] at hn
    rw [Finset.mem_filter, mem_cantorWordsOfLen] at hu
    exact False.elim (Nat.not_le.mpr ( hu.1 ▸ hn ) hu.2.length_le)
  rw [hlow, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_cantorWordWeight_sq_descendants, cantorSqWeightParam_def]

end PrefixAndParameters

section WeightedHaarBasis

/-- Weighted sibling difference `h_w^{(p)} = (1 - p) 1_{C_{w0}} - p 1_{C_{w2}}` in
`CantorL2 p`. -/
noncomputable def weightedHaarVec (p : ℝ) (w : List Bool) : CantorL2 p :=
  ((1 - p : ℝ) : ℂ) • cantorIndicator p (w ++ [false]) -
    (p : ℂ) • cantorIndicator p (w ++ [true])

/-- Definitional formula for `weightedHaarVec`. -/
lemma weightedHaarVec_def (p : ℝ) (w : List Bool) :
    weightedHaarVec p w =
      ((1 - p : ℝ) : ℂ) • cantorIndicator p (w ++ [false]) -
        (p : ℂ) • cantorIndicator p (w ++ [true]) := by rfl

/-- Normalized weighted Haar vector `e_w = (p (1 - p) μ_p(C_w))^{-1/2} h_w^{(p)}` in
`CantorL2 p`. -/
noncomputable def weightedHaarUnit (p : ℝ) (w : List Bool) : CantorL2 p :=
  (((Real.sqrt (p * (1 - p) * cantorWordWeight p w))⁻¹ : ℝ) : ℂ) • weightedHaarVec p w

/-- Definitional formula for `weightedHaarUnit`. -/
lemma weightedHaarUnit_def (p : ℝ) (w : List Bool) :
    weightedHaarUnit p w =
      (((Real.sqrt (p * (1 - p) * cantorWordWeight p w))⁻¹ : ℝ) : ℂ) • weightedHaarVec p w := by
  rfl

/-- Expressing `weightedHaarVec p w` as a positive multiple of `weightedHaarUnit p w`. -/
lemma weightedHaarVec_eq_smul_weightedHaarUnit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (w : List Bool) :
    weightedHaarVec p w =
      ((Real.sqrt (p * (1 - p) * cantorWordWeight p w) : ℝ) : ℂ) • weightedHaarUnit p w := by
  rw [weightedHaarUnit_def, smul_smul]
  have hpos : 0 < Real.sqrt (p * (1 - p) * cantorWordWeight p w) := by
    apply Real.sqrt_pos.mpr
    have hp1' : 0 < 1 - p := sub_pos.mpr hp1
    exact mul_pos (mul_pos hp0 hp1') (cantorWordWeight_pos hp0 hp1 w)
  have hne : (Real.sqrt (p * (1 - p) * cantorWordWeight p w) : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  push_cast
  rw [mul_inv_cancel₀ hne, one_smul]

/-- Left-child cylinder indicator reconstruction `1_{C_{w0}} = h_w^{(p)} + p 1_{C_w}`. -/
theorem cantorIndicator_append_false_eq (p : ℝ) (w : List Bool) :
    cantorIndicator p (w ++ [false]) =
      weightedHaarVec p w + (p : ℂ) • cantorIndicator p w := by
  rw [weightedHaarVec_def, cantorIndicator_eq_add_children p w, smul_add]
  have h1 : (((1 - p : ℝ) : ℂ) + (p : ℂ)) = 1 := by push_cast; ring
  symm
  calc ((1 - p : ℝ) : ℂ) • cantorIndicator p (w ++ [false]) -
          (p : ℂ) • cantorIndicator p (w ++ [true]) +
          ((p : ℂ) • cantorIndicator p (w ++ [false]) +
            (p : ℂ) • cantorIndicator p (w ++ [true]))
      = (((1 - p : ℝ) : ℂ) + (p : ℂ)) • cantorIndicator p (w ++ [false]) := by
          rw [add_smul]; abel
    _ = cantorIndicator p (w ++ [false]) := by rw [h1, one_smul]

/-- Right-child cylinder indicator reconstruction `1_{C_{w2}} = (1 - p) 1_{C_w} - h_w^{(p)}`. -/
theorem cantorIndicator_append_true_eq (p : ℝ) (w : List Bool) :
    cantorIndicator p (w ++ [true]) =
      ((1 - p : ℝ) : ℂ) • cantorIndicator p w - weightedHaarVec p w := by
  rw [weightedHaarVec_def, cantorIndicator_eq_add_children p w, smul_add]
  have h1 : (((1 - p : ℝ) : ℂ) + (p : ℂ)) = 1 := by push_cast; ring
  symm
  calc ((1 - p : ℝ) : ℂ) • cantorIndicator p (w ++ [false]) +
          ((1 - p : ℝ) : ℂ) • cantorIndicator p (w ++ [true]) -
          (((1 - p : ℝ) : ℂ) • cantorIndicator p (w ++ [false]) -
            (p : ℂ) • cantorIndicator p (w ++ [true]))
      = (((1 - p : ℝ) : ℂ) + (p : ℂ)) • cantorIndicator p (w ++ [true]) := by
          rw [add_smul]; abel
    _ = cantorIndicator p (w ++ [true]) := by rw [h1, one_smul]

/-- Inner product of any cylinder indicator `1_{C_u}` against `weightedHaarVec p w`. -/
theorem inner_cantorIndicator_weightedHaarVec {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u w : List Bool) :
    ⟪cantorIndicator p u, weightedHaarVec p w⟫_ℂ =
      if w ++ [false] <+: u then (((1 - p) * cantorWordWeight p u : ℝ) : ℂ)
      else if w ++ [true] <+: u then ((-p * cantorWordWeight p u : ℝ) : ℂ)
      else 0 := by
  rw [weightedHaarVec_def, inner_sub_right, inner_smul_right, inner_smul_right]
  by_cases hf : w ++ [false] <+: u
  · have hnt : ¬ w ++ [true] <+: u := fun ht ↦
      not_append_false_prefix_and_append_true_prefix w u ⟨hf, ht⟩
    have hnu : ¬ u <+: w ++ [true] := fun hut ↦
      (incomparable_append_children w).1 (hf.trans hut)
    simp only [hf, ↓reduceIte]
    rw [inner_cantorIndicator_of_prefix_symm hp0 hp1 hf,
      inner_cantorIndicator_of_incomparable p hnu hnt]
    push_cast; ring
  · simp only [hf, ↓reduceIte]
    by_cases ht : w ++ [true] <+: u
    · have hnu : ¬ u <+: w ++ [false] := fun huf ↦
        (incomparable_append_children w).2 (ht.trans huf)
      simp only [ht, ↓reduceIte]
      rw [inner_cantorIndicator_of_incomparable p hnu hf,
        inner_cantorIndicator_of_prefix_symm hp0 hp1 ht]
      push_cast; ring
    · simp only [ht, ↓reduceIte]
      by_cases huw : u <+: w
      · have huf : u <+: w ++ [false] := huw.trans ⟨[false], rfl⟩
        have hut : u <+: w ++ [true] := huw.trans ⟨[true], rfl⟩
        rw [inner_cantorIndicator_of_prefix hp0 hp1 huf,
          inner_cantorIndicator_of_prefix hp0 hp1 hut,
          cantorWordWeight_append_false, cantorWordWeight_append_true]
        push_cast; ring
      · have hnu_f : ¬ u <+: w ++ [false] := by
          intro huf
          rcases prefix_or_prefix_of_prefix huf ⟨[false], rfl⟩ with h | h
          · exact huw h
          · rcases append_false_prefix_or_append_true_prefix_of_prefix_ne h
              (fun heq ↦ huw (heq ▸ List.prefix_rfl)) with h0 | h1
            · exact hf h0
            · exact not_append_false_prefix_and_append_true_prefix w (w ++ [false])
                ⟨List.prefix_rfl, h1.trans huf⟩
        have hnu_t : ¬ u <+: w ++ [true] := by
          intro hut
          rcases prefix_or_prefix_of_prefix hut ⟨[true], rfl⟩ with h | h
          · exact huw h
          · rcases append_false_prefix_or_append_true_prefix_of_prefix_ne h
              (fun heq ↦ huw (heq ▸ List.prefix_rfl)) with h0 | h1
            · exact not_append_false_prefix_and_append_true_prefix w (w ++ [true])
                ⟨h0.trans hut, List.prefix_rfl⟩
            · exact ht h1
        rw [inner_cantorIndicator_of_incomparable p hnu_f hf,
          inner_cantorIndicator_of_incomparable p hnu_t ht]
        simp

/-- Inner product of `weightedHaarVec p w` against any cylinder indicator `1_{C_u}`. -/
theorem inner_weightedHaarVec_cantorIndicator {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (w u : List Bool) :
    ⟪weightedHaarVec p w, cantorIndicator p u⟫_ℂ =
      if w ++ [false] <+: u then (((1 - p) * cantorWordWeight p u : ℝ) : ℂ)
      else if w ++ [true] <+: u then ((-p * cantorWordWeight p u : ℝ) : ℂ)
      else 0 := by
  rw [← inner_conj_symm, inner_cantorIndicator_weightedHaarVec hp0 hp1 u w]
  split_ifs <;> simp

/-- Squared norm formula `‖h_w^{(p)}‖ ^ 2 = p (1 - p) μ_p(C_w)`. -/
theorem norm_weightedHaarVec_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w : List Bool) :
    ‖weightedHaarVec p w‖ ^ 2 = p * (1 - p) * cantorWordWeight p w := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hexp : ⟪weightedHaarVec p w, weightedHaarVec p w⟫_ℂ =
      ((p * (1 - p) * cantorWordWeight p w : ℝ) : ℂ) := by
    nth_rw 1 [weightedHaarVec_def]
    rw [inner_sub_left, inner_smul_left, inner_smul_left,
      inner_cantorIndicator_weightedHaarVec hp0 hp1 (w ++ [false]) w,
      inner_cantorIndicator_weightedHaarVec hp0 hp1 (w ++ [true]) w]
    simp only [List.prefix_rfl, (incomparable_append_children w).1, ↓reduceIte,
      cantorWordWeight_append_false, cantorWordWeight_append_true, Complex.conj_ofReal]
    push_cast
    ring
  rw [hexp]
  simp

/-- Norm of `weightedHaarVec p w` equals `√(p (1 - p) μ_p(C_w))`. -/
theorem norm_weightedHaarVec {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w : List Bool) :
    ‖weightedHaarVec p w‖ = Real.sqrt (p * (1 - p) * cantorWordWeight p w) := by
  rw [← norm_weightedHaarVec_sq hp0 hp1 w, Real.sqrt_sq (norm_nonneg _)]

/-- Every `weightedHaarVec p w` is nonzero for `0 < p < 1`. -/
theorem weightedHaarVec_ne_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (w : List Bool) :
    weightedHaarVec p w ≠ 0 := by
  intro h0
  have hsq := norm_weightedHaarVec_sq hp0.le hp1.le w
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  have hpos : 0 < p * (1 - p) * cantorWordWeight p w :=
    mul_pos (mul_pos hp0 (sub_pos.mpr hp1)) (cantorWordWeight_pos hp0 hp1 w)
  exact hpos.ne hsq

/-- `weightedHaarUnit p w` has unit norm for `0 < p < 1`. -/
theorem norm_weightedHaarUnit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (w : List Bool) :
    ‖weightedHaarUnit p w‖ = 1 := by
  have hpos : 0 < p * (1 - p) * cantorWordWeight p w :=
    mul_pos (mul_pos hp0 (sub_pos.mpr hp1)) (cantorWordWeight_pos hp0 hp1 w)
  have hspos : 0 < Real.sqrt (p * (1 - p) * cantorWordWeight p w) := Real.sqrt_pos.mpr hpos
  rw [weightedHaarUnit_def, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hspos.le), norm_weightedHaarVec hp0.le hp1.le w,
    inv_mul_cancel₀ hspos.ne']

/-- Every weighted sibling difference is orthogonal to the root vector `φ`. -/
theorem inner_weightedHaarVec_rootVector {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w : List Bool) :
    ⟪weightedHaarVec p w, rootVector p⟫_ℂ = 0 := by
  rw [rootVector_def, inner_weightedHaarVec_cantorIndicator hp0 hp1 w []]
  simp

/-- Symmetry form of orthogonality between `φ` and `weightedHaarVec p w`. -/
theorem inner_rootVector_weightedHaarVec {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w : List Bool) :
    ⟪rootVector p, weightedHaarVec p w⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_weightedHaarVec_rootVector hp0 hp1 w, map_zero]

/-- Normalized weighted Haar vectors are orthogonal to `φ`. -/
theorem inner_weightedHaarUnit_rootVector {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w : List Bool) :
    ⟪weightedHaarUnit p w, rootVector p⟫_ℂ = 0 := by
  rw [weightedHaarUnit_def, inner_smul_left, inner_weightedHaarVec_rootVector hp0 hp1 w, mul_zero]

/-- Symmetry form of orthogonality between `φ` and `weightedHaarUnit p w`. -/
theorem inner_rootVector_weightedHaarUnit {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w : List Bool) :
    ⟪rootVector p, weightedHaarUnit p w⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_weightedHaarUnit_rootVector hp0 hp1 w, map_zero]

private lemma inner_weightedHaarVec_eq_zero_of_not_prefix {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {u v : List Bool} (huv : u ≠ v) (hnvu : ¬ v <+: u) :
    ⟪weightedHaarVec p u, weightedHaarVec p v⟫_ℂ = 0 := by
  have hnot : ∀ (b₁ b₂ : Bool), ¬ v ++ [b₂] <+: u ++ [b₁] := by
    intro b₁ b₂ hpref
    have hv : v <+: u ++ [b₁] := (List.prefix_append v [b₂]).trans hpref
    rcases prefix_or_prefix_of_prefix hv (List.prefix_append u [b₁]) with h1 | h1
    · exact hnvu h1
    · have hlen : v.length + 1 ≤ u.length + 1 := by
        simpa using hpref.length_le
      have heq : u = v := h1.eq_of_length (le_antisymm h1.length_le (Nat.le_of_succ_le_succ hlen))
      exact huv heq
  nth_rw 1 [weightedHaarVec_def]
  rw [inner_sub_left, inner_smul_left, inner_smul_left,
    inner_cantorIndicator_weightedHaarVec hp0 hp1 (u ++ [false]) v,
    inner_cantorIndicator_weightedHaarVec hp0 hp1 (u ++ [true]) v]
  simp [hnot false false, hnot false true, hnot true false, hnot true true]

/-- Distinct words give orthogonal weighted sibling differences in `CantorL2 p`. -/
theorem inner_weightedHaarVec_eq_zero_of_ne {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {u v : List Bool} (huv : u ≠ v) :
    ⟪weightedHaarVec p u, weightedHaarVec p v⟫_ℂ = 0 := by
  by_cases hnvu : v <+: u
  · have hnuv : ¬ u <+: v := fun h ↦ huv (eq_of_prefix_of_prefix h hnvu)
    rw [← inner_conj_symm, inner_weightedHaarVec_eq_zero_of_not_prefix hp0 hp1 huv.symm hnuv,
      map_zero]
  · exact inner_weightedHaarVec_eq_zero_of_not_prefix hp0 hp1 huv hnvu

/-- Distinct words give orthogonal normalized weighted Haar vectors in `CantorL2 p`. -/
theorem inner_weightedHaarUnit_eq_zero_of_ne {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {u v : List Bool} (huv : u ≠ v) :
    ⟪weightedHaarUnit p u, weightedHaarUnit p v⟫_ℂ = 0 := by
  rw [weightedHaarUnit_def, weightedHaarUnit_def, inner_smul_left, inner_smul_right,
    inner_weightedHaarVec_eq_zero_of_ne hp0 hp1 huv, mul_zero, mul_zero]

/-- Full tree-indexed weighted Haar family `Option (List Bool) → CantorL2 p`, mapping `none` to
`rootVector p` and `some w` to `weightedHaarUnit p w`. -/
noncomputable def weightedHaarSystem (p : ℝ) (i : Option (List Bool)) : CantorL2 p :=
  Option.elim i (rootVector p) (weightedHaarUnit p)

/-- Definitional formula for `weightedHaarSystem`. -/
lemma weightedHaarSystem_def (p : ℝ) (i : Option (List Bool)) :
    weightedHaarSystem p i = Option.elim i (rootVector p) (weightedHaarUnit p) := by rfl

@[simp]
lemma weightedHaarSystem_none (p : ℝ) : weightedHaarSystem p none = rootVector p := by rfl

@[simp]
lemma weightedHaarSystem_some (p : ℝ) (w : List Bool) :
    weightedHaarSystem p (some w) = weightedHaarUnit p w := by rfl

/-- For `0 < p < 1`, the full weighted Haar family `weightedHaarSystem p` is orthonormal in
`CantorL2 p`. -/
theorem orthonormal_weightedHaarSystem {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Orthonormal ℂ (weightedHaarSystem p) := by
  rw [orthonormal_iff_ite]
  intro i j
  cases i with
  | none =>
    cases j with
    | none =>
      simp only [↓reduceIte, weightedHaarSystem_none]
      rw [inner_self_eq_norm_sq_to_K, norm_rootVector]
      simp
    | some v =>
      simp [inner_rootVector_weightedHaarUnit hp0.le hp1.le v]
  | some u =>
    cases j with
    | none =>
      simp [inner_weightedHaarUnit_rootVector hp0.le hp1.le u]
    | some v =>
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte, weightedHaarSystem_some]
        rw [inner_self_eq_norm_sq_to_K, norm_weightedHaarUnit hp0 hp1 u]
        simp
      · simp [huv, inner_weightedHaarUnit_eq_zero_of_ne hp0.le hp1.le huv]

/-- Every cylinder indicator `1_{C_w}` lies in the linear span of `weightedHaarSystem p` for
`0 < p < 1`. -/
theorem cantorIndicator_mem_span_weightedHaarSystem {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (w : List Bool) :
    cantorIndicator p w ∈ Submodule.span ℂ (Set.range (weightedHaarSystem p)) := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [cantorIndicator_nil]
    exact Submodule.subset_span ⟨none, weightedHaarSystem_none p⟩
  | append_singleton u b ih =>
    have hvec : weightedHaarVec p u ∈ Submodule.span ℂ (Set.range (weightedHaarSystem p)) := by
      rw [weightedHaarVec_eq_smul_weightedHaarUnit hp0 hp1 u]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨some u, weightedHaarSystem_some p u⟩)
    cases b
    · rw [cantorIndicator_append_false_eq]
      exact Submodule.add_mem _ hvec (Submodule.smul_mem _ _ ih)
    · rw [cantorIndicator_append_true_eq]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ ih) hvec

/-- Finite-level unnormalized weighted Haar family `{φ} ∪ {h_w^{(p)} : |w| < m}` indexed by
`WeightedHaarIdx m`. -/
noncomputable def weightedHaarFiniteFamily (p : ℝ) (m : ℕ) (i : WeightedHaarIdx m) :
    CantorL2 p :=
  Option.elim i (rootVector p) (fun w ↦ weightedHaarVec p w.1)

/-- Definitional formula for `weightedHaarFiniteFamily`. -/
lemma weightedHaarFiniteFamily_def (p : ℝ) (m : ℕ) (i : WeightedHaarIdx m) :
    weightedHaarFiniteFamily p m i =
      Option.elim i (rootVector p) (fun w ↦ weightedHaarVec p w.1) := by rfl

@[simp]
lemma weightedHaarFiniteFamily_none (p : ℝ) (m : ℕ) :
    weightedHaarFiniteFamily p m none = rootVector p := by rfl

@[simp]
lemma weightedHaarFiniteFamily_some (p : ℝ) (m : ℕ) (w : cantorWordsLt m) :
    weightedHaarFiniteFamily p m (some w) = weightedHaarVec p w.1 := by rfl

/-- Finite-level normalized weighted Haar family `{e_φ} ∪ {e_w : |w| < m}` indexed by
`WeightedHaarIdx m`. -/
noncomputable def weightedHaarFiniteUnit (p : ℝ) (m : ℕ) (i : WeightedHaarIdx m) :
    CantorL2 p :=
  Option.elim i (rootVector p) (fun w ↦ weightedHaarUnit p w.1)

/-- Definitional formula for `weightedHaarFiniteUnit`. -/
lemma weightedHaarFiniteUnit_def (p : ℝ) (m : ℕ) (i : WeightedHaarIdx m) :
    weightedHaarFiniteUnit p m i =
      Option.elim i (rootVector p) (fun w ↦ weightedHaarUnit p w.1) := by rfl

@[simp]
lemma weightedHaarFiniteUnit_none (p : ℝ) (m : ℕ) :
    weightedHaarFiniteUnit p m none = rootVector p := by rfl

@[simp]
lemma weightedHaarFiniteUnit_some (p : ℝ) (m : ℕ) (w : cantorWordsLt m) :
    weightedHaarFiniteUnit p m (some w) = weightedHaarUnit p w.1 := by rfl

/-- `weightedHaarVec p w` belongs to `cantorFrameSubspace p m` when `w.length < m`. -/
lemma weightedHaarVec_mem_cantorFrameSubspace (p : ℝ) {m : ℕ} {w : List Bool}
    (hw : w.length < m) :
    weightedHaarVec p w ∈ cantorFrameSubspace p m := by
  rw [weightedHaarVec_def]
  have hf : (w ++ [false]).length ≤ m := by simp; omega
  have ht : (w ++ [true]).length ≤ m := by simp; omega
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ _ (cantorIndicator_mem_cantorFrameSubspace p hf))
    (Submodule.smul_mem _ _ (cantorIndicator_mem_cantorFrameSubspace p ht))

/-- `weightedHaarUnit p w` belongs to `cantorFrameSubspace p m` when `w.length < m`. -/
lemma weightedHaarUnit_mem_cantorFrameSubspace (p : ℝ) {m : ℕ} {w : List Bool}
    (hw : w.length < m) :
    weightedHaarUnit p w ∈ cantorFrameSubspace p m := by
  rw [weightedHaarUnit_def]
  exact Submodule.smul_mem _ _ (weightedHaarVec_mem_cantorFrameSubspace p hw)

private lemma weightedHaarFiniteFamily_mem_subspace (p : ℝ) (m : ℕ) (i : WeightedHaarIdx m) :
    weightedHaarFiniteFamily p m i ∈ cantorFrameSubspace p m := by
  cases i with
  | none => exact rootVector_mem_cantorFrameSubspace p m
  | some w => exact weightedHaarVec_mem_cantorFrameSubspace p (mem_cantorWordsLt.mp w.2)

private lemma weightedHaarFiniteUnit_mem_subspace (p : ℝ) (m : ℕ) (i : WeightedHaarIdx m) :
    weightedHaarFiniteUnit p m i ∈ cantorFrameSubspace p m := by
  cases i with
  | none => exact rootVector_mem_cantorFrameSubspace p m
  | some w => exact weightedHaarUnit_mem_cantorFrameSubspace p (mem_cantorWordsLt.mp w.2)

/-- Pairwise orthogonality of the finite-level weighted Haar family `weightedHaarFiniteFamily p m`
for `0 ≤ p ≤ 1`. -/
theorem pairwise_orthogonal_weightedHaarFiniteFamily {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m : ℕ) :
    Pairwise fun i j : WeightedHaarIdx m ↦
      ⟪weightedHaarFiniteFamily p m i, weightedHaarFiniteFamily p m j⟫_ℂ = 0 := by
  intro i j hij
  cases i with
  | none =>
    cases j with
    | none => exact False.elim (hij rfl)
    | some v => exact inner_rootVector_weightedHaarVec hp0 hp1 v.1
  | some u =>
    cases j with
    | none => exact inner_weightedHaarVec_rootVector hp0 hp1 u.1
    | some v =>
      exact inner_weightedHaarVec_eq_zero_of_ne hp0 hp1
        (fun h ↦ hij (congrArg some (Subtype.ext h)))

/-- Every member of `weightedHaarFiniteFamily p m` is nonzero for `0 < p < 1`. -/
theorem weightedHaarFiniteFamily_ne_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ)
    (i : WeightedHaarIdx m) :
    weightedHaarFiniteFamily p m i ≠ 0 := by
  cases i with
  | none =>
    rw [weightedHaarFiniteFamily_none, rootVector_def]
    exact cantorIndicator_ne_zero hp0 hp1 []
  | some w => exact weightedHaarVec_ne_zero hp0 hp1 w.1

/-- Linear independence of `weightedHaarFiniteFamily p m` for `0 < p < 1`. -/
theorem linearIndependent_weightedHaarFiniteFamily {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    LinearIndependent ℂ (weightedHaarFiniteFamily p m) :=
  linearIndependent_of_ne_zero_of_inner_eq_zero
    (weightedHaarFiniteFamily_ne_zero hp0 hp1 m)
    (pairwise_orthogonal_weightedHaarFiniteFamily hp0.le hp1.le m)

/-- The linear span of `weightedHaarFiniteFamily p m` equals `cantorFrameSubspace p m`. -/
theorem span_weightedHaarFiniteFamily_eq (p : ℝ) (m : ℕ) :
    Submodule.span ℂ (Set.range (weightedHaarFiniteFamily p m)) = cantorFrameSubspace p m := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact weightedHaarFiniteFamily_mem_subspace p m i
  · rw [cantorFrameSubspace_def, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    have hulen : u.length ≤ m := mem_cantorWordsUpTo.mp (Finset.mem_coe.mp hu)
    clear hu
    induction u using List.reverseRecOn with
    | nil =>
      rw [cantorIndicator_nil]
      exact Submodule.subset_span ⟨none, weightedHaarFiniteFamily_none p m⟩
    | append_singleton w b ih =>
      have hw : w.length < m := by simp at hulen; omega
      have ihw := ih hw.le
      have hvec : weightedHaarVec p w ∈
          Submodule.span ℂ (Set.range (weightedHaarFiniteFamily p m)) :=
        Submodule.subset_span ⟨some ⟨w, mem_cantorWordsLt.mpr hw⟩, rfl⟩
      cases b
      · rw [cantorIndicator_append_false_eq]
        exact Submodule.add_mem _ hvec (Submodule.smul_mem _ _ ihw)
      · rw [cantorIndicator_append_true_eq]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ ihw) hvec

/-- For `0 < p < 1`, the span of the normalized family `weightedHaarFiniteUnit p m` equals
`cantorFrameSubspace p m`. -/
theorem span_weightedHaarFiniteUnit_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    Submodule.span ℂ (Set.range (weightedHaarFiniteUnit p m)) = cantorFrameSubspace p m := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact weightedHaarFiniteUnit_mem_subspace p m i
  · rw [← span_weightedHaarFiniteFamily_eq p m, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    cases i with
    | none =>
      exact Submodule.subset_span ⟨none, weightedHaarFiniteUnit_none p m⟩
    | some w =>
      rw [weightedHaarFiniteFamily_some, weightedHaarVec_eq_smul_weightedHaarUnit hp0 hp1 w.1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨some w, rfl⟩)

/-- For `0 < p < 1`, `weightedHaarFiniteUnit p m` is an orthonormal family in `CantorL2 p`. -/
theorem orthonormal_weightedHaarFiniteUnit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    Orthonormal ℂ (weightedHaarFiniteUnit p m) := by
  have heq : weightedHaarFiniteUnit p m =
      weightedHaarSystem p ∘ Option.map Subtype.val := by
    ext i; cases i <;> rfl
  rw [heq]
  exact (orthonormal_weightedHaarSystem hp0 hp1).comp _
    (Option.map_injective Subtype.val_injective)

private lemma top_le_span_subtype {p : ℝ} {ι : Type*} {S : Submodule ℂ (CantorL2 p)}
    (f : ι → CantorL2 p) (hf : ∀ i, f i ∈ S)
    (hspan : Submodule.span ℂ (Set.range f) = S) :
    ⊤ ≤ Submodule.span ℂ (Set.range fun i ↦ (⟨f i, hf i⟩ : S)) := by
  intro x _
  have hx : x.1 ∈ (Submodule.span ℂ (Set.range fun i ↦ (⟨f i, hf i⟩ : S))).map S.subtype := by
    rw [Submodule.map_span, ← Set.range_comp]
    change x.1 ∈ Submodule.span ℂ (Set.range f)
    rw [hspan]; exact x.2
  rcases Submodule.mem_map.mp hx with ⟨y, hy, hyx⟩
  exact Subtype.ext hyx ▸ hy

/-- Unnormalized orthogonal basis `{φ} ∪ {h_w^{(p)} : |w| < m}` of `cantorFrameSubspace p m`
for `0 < p < 1`. -/
noncomputable def weightedHaarBasis {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    Module.Basis (WeightedHaarIdx m) ℂ (cantorFrameSubspace p m) :=
  let v : WeightedHaarIdx m → cantorFrameSubspace p m :=
    fun i ↦ ⟨weightedHaarFiniteFamily p m i, weightedHaarFiniteFamily_mem_subspace p m i⟩
  have hli : LinearIndependent ℂ v :=
    LinearIndependent.of_comp (cantorFrameSubspace p m).subtype
      (linearIndependent_weightedHaarFiniteFamily hp0 hp1 m)
  Module.Basis.mk hli
    (top_le_span_subtype (weightedHaarFiniteFamily p m)
      (weightedHaarFiniteFamily_mem_subspace p m) (span_weightedHaarFiniteFamily_eq p m))

@[simp]
theorem coe_weightedHaarBasis_apply {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ)
    (i : WeightedHaarIdx m) :
    (weightedHaarBasis hp0 hp1 m i : CantorL2 p) = weightedHaarFiniteFamily p m i := by
  rw [weightedHaarBasis, Module.Basis.mk_apply]

/-- Orthonormal basis `{e_φ} ∪ {e_w : |w| < m}` of `cantorFrameSubspace p m` for `0 < p < 1`. -/
noncomputable def weightedHaarOrthonormalBasis {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    OrthonormalBasis (WeightedHaarIdx m) ℂ (cantorFrameSubspace p m) :=
  let v : WeightedHaarIdx m → cantorFrameSubspace p m :=
    fun i ↦ ⟨weightedHaarFiniteUnit p m i, weightedHaarFiniteUnit_mem_subspace p m i⟩
  have hon : Orthonormal ℂ v := by
    rw [← (cantorFrameSubspace p m).subtypeₗᵢ.orthonormal_comp_iff]
    exact orthonormal_weightedHaarFiniteUnit hp0 hp1 m
  OrthonormalBasis.mk hon
    (top_le_span_subtype (weightedHaarFiniteUnit p m)
      (weightedHaarFiniteUnit_mem_subspace p m) (span_weightedHaarFiniteUnit_eq hp0 hp1 m))

@[simp]
theorem coe_weightedHaarOrthonormalBasis_apply {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ)
    (i : WeightedHaarIdx m) :
    (weightedHaarOrthonormalBasis hp0 hp1 m i : CantorL2 p) = weightedHaarFiniteUnit p m i := by
  rw [weightedHaarOrthonormalBasis, OrthonormalBasis.coe_mk]

/-- Restriction `K_m|_{ℱ_m}` of `cantorFrameOp p m` to its invariant subspace
`cantorFrameSubspace p m`. -/
noncomputable def cantorFrameOpRestrict (p : ℝ) (m : ℕ) :
    cantorFrameSubspace p m →L[ℂ] cantorFrameSubspace p m :=
  (cantorFrameOp p m).restrict (cantorFrameOp_mapsTo_subspace p m)

/-- Definitional formula for `cantorFrameOpRestrict`. -/
lemma cantorFrameOpRestrict_def (p : ℝ) (m : ℕ) :
    cantorFrameOpRestrict p m =
      (cantorFrameOp p m).restrict (cantorFrameOp_mapsTo_subspace p m) := by rfl

@[simp]
lemma coe_cantorFrameOpRestrict_apply (p : ℝ) (m : ℕ) (x : cantorFrameSubspace p m) :
    (cantorFrameOpRestrict p m x : CantorL2 p) = cantorFrameOp p m x := by
  rw [cantorFrameOpRestrict_def, ContinuousLinearMap.restrict_apply]

/-- Combined invariance of `cantorFrameSubspace p m` and orthogonal-complement vanishing for
`cantorFrameOp p m`. -/
theorem cantorFrameOp_invariant_and_vanishes_orthogonal (p : ℝ) (m : ℕ) :
    (∀ f ∈ cantorFrameSubspace p m, cantorFrameOp p m f ∈ cantorFrameSubspace p m) ∧
      (∀ f ∈ (cantorFrameSubspace p m)ᗮ, cantorFrameOp p m f = 0) :=
  ⟨cantorFrameOp_mapsTo_subspace p m, fun _ hf ↦ cantorFrameOp_eq_zero_of_mem_orthogonal hf⟩

end WeightedHaarBasis

section FrameMatrixCoefficients

/-- Branch sign `σ(u, v) = 1 - p` if `v` begins with `u0`, and `-p` otherwise. -/
noncomputable def weightedHaarBranchSign (p : ℝ) (u v : List Bool) : ℝ :=
  if u ++ [false] <+: v then 1 - p else -p

/-- Definitional formula for `weightedHaarBranchSign`. -/
lemma weightedHaarBranchSign_def (p : ℝ) (u v : List Bool) :
    weightedHaarBranchSign p u v = if u ++ [false] <+: v then 1 - p else -p := by rfl

lemma weightedHaarBranchSign_of_append_false_prefix (p : ℝ) {u v : List Bool}
    (h : u ++ [false] <+: v) :
    weightedHaarBranchSign p u v = 1 - p := by
  rw [weightedHaarBranchSign_def]
  simp [h]

lemma weightedHaarBranchSign_of_append_true_prefix (p : ℝ) {u v : List Bool}
    (h : u ++ [true] <+: v) :
    weightedHaarBranchSign p u v = -p := by
  have hnf : ¬ u ++ [false] <+: v :=
    fun hf ↦ not_append_false_prefix_and_append_true_prefix u v ⟨hf, h⟩
  rw [weightedHaarBranchSign_def]
  simp [hnf]

private lemma sum_children_weight_sq_upTo (p : ℝ) {m : ℕ} {w : List Bool} (hw : w.length < m)
    (c₀ c₁ : ℝ) :
    (∑ u ∈ cantorWordsUpTo m,
        (if w ++ [false] <+: u then ((c₀ : ℂ) * (cantorWordWeight p u : ℂ) ^ 2)
         else if w ++ [true] <+: u then ((c₁ : ℂ) * (cantorWordWeight p u : ℂ) ^ 2)
         else 0)) =
      (((c₀ * p ^ 2 + c₁ * (1 - p) ^ 2) * (cantorWordWeight p w) ^ 2 *
        ∑ j ∈ Finset.range (m - w.length), (cantorSqWeightParam p) ^ j : ℝ) : ℂ) := by
  have hsplit : (∑ u ∈ cantorWordsUpTo m,
      (if w ++ [false] <+: u then ((c₀ : ℂ) * (cantorWordWeight p u : ℂ) ^ 2)
       else if w ++ [true] <+: u then ((c₁ : ℂ) * (cantorWordWeight p u : ℂ) ^ 2)
       else 0)) =
      (c₀ : ℂ) * (∑ u ∈ (cantorWordsUpTo m).filter (fun u ↦ w ++ [false] <+: u),
        (cantorWordWeight p u : ℂ) ^ 2) +
      (c₁ : ℂ) * (∑ u ∈ (cantorWordsUpTo m).filter (fun u ↦ w ++ [true] <+: u),
        (cantorWordWeight p u : ℂ) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hf : w ++ [false] <+: u
    · have hnt : ¬ w ++ [true] <+: u := fun ht ↦
        not_append_false_prefix_and_append_true_prefix w u ⟨hf, ht⟩
      simp [hf, hnt]
    · by_cases ht : w ++ [true] <+: u <;> simp [hf, ht]
  rw [hsplit]
  have hwf : (w ++ [false]).length ≤ m := by simp; omega
  have hwt : (w ++ [true]).length ≤ m := by simp; omega
  have hlenf : m - (w ++ [false]).length + 1 = m - w.length := by simp; omega
  have hlent : m - (w ++ [true]).length + 1 = m - w.length := by simp; omega
  have hsf := sum_cantorWordWeight_sq_descendants_upTo p hwf
  have hst := sum_cantorWordWeight_sq_descendants_upTo p hwt
  rw [hlenf, cantorWordWeight_append_false] at hsf
  rw [hlent, cantorWordWeight_append_true] at hst
  have hcast : ∀ s : Finset (List Bool),
      (∑ u ∈ s, (cantorWordWeight p u : ℂ) ^ 2) =
        ((∑ u ∈ s, (cantorWordWeight p u) ^ 2 : ℝ) : ℂ) := fun s ↦ by push_cast; rfl
  rw [hcast, hcast, hsf, hst]
  push_cast
  ring

/-- Root-difference coupling `⟪h_w^{(p)}, K_m φ⟫` for `w.length < m`. -/
theorem inner_weightedHaarVec_cantorFrameOp_rootVector {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {m : ℕ} {w : List Bool} (hw : w.length < m) :
    ⟪weightedHaarVec p w, cantorFrameOp p m (rootVector p)⟫_ℂ =
      ((p * (1 - p) * (2 * p - 1) * (cantorWordWeight p w) ^ 2 *
        ∑ j ∈ Finset.range (m - w.length), (cantorSqWeightParam p) ^ j : ℝ) : ℂ) := by
  rw [inner_cantorFrameOp_eq]
  have hterm : ∀ u ∈ cantorWordsUpTo m,
      ⟪weightedHaarVec p w, cantorIndicator p u⟫_ℂ *
        ⟪cantorIndicator p u, rootVector p⟫_ℂ =
      if w ++ [false] <+: u then ((1 - p : ℝ) : ℂ) * ((cantorWordWeight p u : ℂ) ^ 2)
      else if w ++ [true] <+: u then ((-p : ℝ) : ℂ) * ((cantorWordWeight p u : ℂ) ^ 2)
      else 0 := fun u _ ↦ by
    rw [rootVector_def, inner_cantorIndicator_of_prefix_symm hp0 hp1 List.nil_prefix,
      inner_weightedHaarVec_cantorIndicator hp0 hp1 w u]
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl hterm, sum_children_weight_sq_upTo p hw (1 - p) (-p)]
  push_cast; ring

/-- Symmetry form `⟪φ, K_m h_w^{(p)}⟫` of the root-difference coupling for `w.length < m`. -/
theorem inner_rootVector_cantorFrameOp_weightedHaarVec {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {m : ℕ} {w : List Bool} (hw : w.length < m) :
    ⟪rootVector p, cantorFrameOp p m (weightedHaarVec p w)⟫_ℂ =
      ((p * (1 - p) * (2 * p - 1) * (cantorWordWeight p w) ^ 2 *
        ∑ j ∈ Finset.range (m - w.length), (cantorSqWeightParam p) ^ j : ℝ) : ℂ) := by
  have hs := (isSelfAdjoint_cantorFrameOp p m).isSymmetric (weightedHaarVec p w) (rootVector p)
  dsimp only [ContinuousLinearMap.coe_coe] at hs
  rw [← inner_conj_symm, hs, inner_weightedHaarVec_cantorFrameOp_rootVector hp0 hp1 hw,
    Complex.conj_ofReal]

/-- Diagonal difference matrix entry `⟪h_w^{(p)}, K_m h_w^{(p)}⟫` for `w.length < m`. -/
theorem inner_weightedHaarVec_cantorFrameOp_self {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {m : ℕ} {w : List Bool} (hw : w.length < m) :
    ⟪weightedHaarVec p w, cantorFrameOp p m (weightedHaarVec p w)⟫_ℂ =
      ((2 * p ^ 2 * (1 - p) ^ 2 * (cantorWordWeight p w) ^ 2 *
        ∑ j ∈ Finset.range (m - w.length), (cantorSqWeightParam p) ^ j : ℝ) : ℂ) := by
  rw [inner_cantorFrameOp_eq]
  have hterm : ∀ u ∈ cantorWordsUpTo m,
      ⟪weightedHaarVec p w, cantorIndicator p u⟫_ℂ *
        ⟪cantorIndicator p u, weightedHaarVec p w⟫_ℂ =
      if w ++ [false] <+: u then (((1 - p) ^ 2 : ℝ) : ℂ) * ((cantorWordWeight p u : ℂ) ^ 2)
      else if w ++ [true] <+: u then ((p ^ 2 : ℝ) : ℂ) * ((cantorWordWeight p u : ℂ) ^ 2)
      else 0 := fun u _ ↦ by
    rw [inner_weightedHaarVec_cantorIndicator hp0 hp1 w u,
      inner_cantorIndicator_weightedHaarVec hp0 hp1 u w]
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl hterm, sum_children_weight_sq_upTo p hw ((1 - p) ^ 2) (p ^ 2)]
  push_cast; ring

/-- Off-diagonal vanishing `⟪h_u^{(p)}, K_m h_v^{(p)}⟫ = 0` for incomparable words `u, v`. -/
theorem inner_weightedHaarVec_cantorFrameOp_of_incomparable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m : ℕ) {u v : List Bool} (h1 : ¬ u <+: v) (h2 : ¬ v <+: u) :
    ⟪weightedHaarVec p u, cantorFrameOp p m (weightedHaarVec p v)⟫_ℂ = 0 := by
  rw [inner_cantorFrameOp_eq]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [inner_weightedHaarVec_cantorIndicator hp0 hp1 u t,
    inner_cantorIndicator_weightedHaarVec hp0 hp1 t v]
  have hdisj : ∀ (b₁ b₂ : Bool), ¬ (u ++ [b₁] <+: t ∧ v ++ [b₂] <+: t) := by
    rintro b₁ b₂ ⟨hu, hv⟩
    rcases prefix_or_prefix_of_prefix ((List.prefix_append u [b₁]).trans hu)
      ((List.prefix_append v [b₂]).trans hv) with h | h
    · exact h1 h
    · exact h2 h
  by_cases huf : u ++ [false] <+: t
  · have hvf : ¬ v ++ [false] <+: t := fun hvf ↦ hdisj false false ⟨huf, hvf⟩
    have hvt : ¬ v ++ [true] <+: t := fun hvt ↦ hdisj false true ⟨huf, hvt⟩
    simp [huf, hvf, hvt]
  · by_cases hut : u ++ [true] <+: t
    · have hvf : ¬ v ++ [false] <+: t := fun hvf ↦ hdisj true false ⟨hut, hvf⟩
      have hvt : ¬ v ++ [true] <+: t := fun hvt ↦ hdisj true true ⟨hut, hvt⟩
      simp [huf, hut, hvf, hvt]
    · simp [huf, hut]

/-- Off-diagonal difference entry `⟪h_u^{(p)}, K_m h_v^{(p)}⟫` when `v` begins with `u ++ [false]`
and `v.length < m`. -/
theorem inner_weightedHaarVec_cantorFrameOp_of_append_false_prefix {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {m : ℕ} {u v : List Bool} (huv : u ++ [false] <+: v) (hv : v.length < m) :
    ⟪weightedHaarVec p u, cantorFrameOp p m (weightedHaarVec p v)⟫_ℂ =
      ((p * (1 - p) ^ 2 * (2 * p - 1) * (cantorWordWeight p v) ^ 2 *
        ∑ j ∈ Finset.range (m - v.length), (cantorSqWeightParam p) ^ j : ℝ) : ℂ) := by
  rw [inner_cantorFrameOp_eq]
  have hterm : ∀ t ∈ cantorWordsUpTo m,
      ⟪weightedHaarVec p u, cantorIndicator p t⟫_ℂ *
        ⟪cantorIndicator p t, weightedHaarVec p v⟫_ℂ =
      if v ++ [false] <+: t then (((1 - p) ^ 2 : ℝ) : ℂ) * ((cantorWordWeight p t : ℂ) ^ 2)
      else if v ++ [true] <+: t then
        ((-p * (1 - p) : ℝ) : ℂ) * ((cantorWordWeight p t : ℂ) ^ 2)
      else 0 := fun t _ ↦ by
    rw [inner_weightedHaarVec_cantorIndicator hp0 hp1 u t,
      inner_cantorIndicator_weightedHaarVec hp0 hp1 t v]
    by_cases hvf : v ++ [false] <+: t
    · have huf : u ++ [false] <+: t := huv.trans ((List.prefix_append v [false]).trans hvf)
      simp only [hvf, huf, ↓reduceIte]; push_cast; ring
    · by_cases hvt : v ++ [true] <+: t
      · have huf : u ++ [false] <+: t := huv.trans ((List.prefix_append v [true]).trans hvt)
        simp only [hvf, hvt, huf, ↓reduceIte]; push_cast; ring
      · simp [hvf, hvt]
  rw [Finset.sum_congr rfl hterm, sum_children_weight_sq_upTo p hv ((1 - p) ^ 2) (-p * (1 - p))]
  push_cast; ring

/-- Off-diagonal difference entry `⟪h_u^{(p)}, K_m h_v^{(p)}⟫` when `v` begins with `u ++ [true]`
and `v.length < m`. -/
theorem inner_weightedHaarVec_cantorFrameOp_of_append_true_prefix {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {m : ℕ} {u v : List Bool} (huv : u ++ [true] <+: v) (hv : v.length < m) :
    ⟪weightedHaarVec p u, cantorFrameOp p m (weightedHaarVec p v)⟫_ℂ =
      ((-p ^ 2 * (1 - p) * (2 * p - 1) * (cantorWordWeight p v) ^ 2 *
        ∑ j ∈ Finset.range (m - v.length), (cantorSqWeightParam p) ^ j : ℝ) : ℂ) := by
  rw [inner_cantorFrameOp_eq]
  have hterm : ∀ t ∈ cantorWordsUpTo m,
      ⟪weightedHaarVec p u, cantorIndicator p t⟫_ℂ *
        ⟪cantorIndicator p t, weightedHaarVec p v⟫_ℂ =
      if v ++ [false] <+: t then ((-p * (1 - p) : ℝ) : ℂ) * ((cantorWordWeight p t : ℂ) ^ 2)
      else if v ++ [true] <+: t then ((p ^ 2 : ℝ) : ℂ) * ((cantorWordWeight p t : ℂ) ^ 2)
      else 0 := fun t _ ↦ by
    rw [inner_weightedHaarVec_cantorIndicator hp0 hp1 u t,
      inner_cantorIndicator_weightedHaarVec hp0 hp1 t v]
    by_cases hvf : v ++ [false] <+: t
    · have hut : u ++ [true] <+: t := huv.trans ((List.prefix_append v [false]).trans hvf)
      have hnuf : ¬ u ++ [false] <+: t := fun huf ↦
        not_append_false_prefix_and_append_true_prefix u t ⟨huf, hut⟩
      simp only [hvf, hnuf, hut, ↓reduceIte]; push_cast; ring
    · by_cases hvt : v ++ [true] <+: t
      · have hut : u ++ [true] <+: t := huv.trans ((List.prefix_append v [true]).trans hvt)
        have hnuf : ¬ u ++ [false] <+: t := fun huf ↦
          not_append_false_prefix_and_append_true_prefix u t ⟨huf, hut⟩
        simp only [hvf, hvt, hnuf, hut, ↓reduceIte]; push_cast; ring
      · simp [hvf, hvt]
  rw [Finset.sum_congr rfl hterm, sum_children_weight_sq_upTo p hv (-p * (1 - p)) (p ^ 2)]
  push_cast; ring

/-- Unified proper-prefix formula for `⟪h_u^{(p)}, K_m h_v^{(p)}⟫` (`u <+: v`, `u ≠ v`,
`v.length < m`) in terms of `weightedHaarBranchSign p u v`. -/
theorem inner_weightedHaarVec_cantorFrameOp_of_prefix_ne {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {m : ℕ} {u v : List Bool} (huv : u <+: v) (hne : u ≠ v) (hv : v.length < m) :
    ⟪weightedHaarVec p u, cantorFrameOp p m (weightedHaarVec p v)⟫_ℂ =
      ((p * (1 - p) * weightedHaarBranchSign p u v * (2 * p - 1) *
        (cantorWordWeight p v) ^ 2 *
        ∑ j ∈ Finset.range (m - v.length), (cantorSqWeightParam p) ^ j : ℝ) : ℂ) := by
  rcases append_false_prefix_or_append_true_prefix_of_prefix_ne huv hne with hf | ht
  · rw [inner_weightedHaarVec_cantorFrameOp_of_append_false_prefix hp0 hp1 hf hv,
      weightedHaarBranchSign_of_append_false_prefix p hf]
    push_cast; ring
  · rw [inner_weightedHaarVec_cantorFrameOp_of_append_true_prefix hp0 hp1 ht hv,
      weightedHaarBranchSign_of_append_true_prefix p ht]
    push_cast; ring

/-- Tree-bandedness of the difference-difference block: `⟪e_v, K_m e_u⟫ = 0` unless `u` and `v`
are comparable (`u <+: v ∨ v <+: u`). -/
theorem inner_weightedHaarUnit_cantorFrameOp_eq_zero_of_not_comparable {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (m : ℕ) {u v : List Bool} (h : ¬ (u <+: v ∨ v <+: u)) :
    ⟪weightedHaarUnit p v, cantorFrameOp p m (weightedHaarUnit p u)⟫_ℂ = 0 := by
  push Not at h
  rw [weightedHaarUnit_def, weightedHaarUnit_def, map_smul, inner_smul_left, inner_smul_right,
    inner_weightedHaarVec_cantorFrameOp_of_incomparable hp0 hp1 m h.2 h.1, mul_zero, mul_zero]

/-- Matrix of `K_m|_{ℱ_m}` with respect to `weightedHaarOrthonormalBasis hp0 hp1 m`. -/
noncomputable def weightedHaarFrameMatrix {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    Matrix (WeightedHaarIdx m) (WeightedHaarIdx m) ℂ :=
  LinearMap.toMatrixOrthonormal (weightedHaarOrthonormalBasis hp0 hp1 m)
    (cantorFrameOpRestrict p m).toLinearMap

/-- Definitional formula for `weightedHaarFrameMatrix`. -/
lemma weightedHaarFrameMatrix_def {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    weightedHaarFrameMatrix hp0 hp1 m =
      LinearMap.toMatrixOrthonormal (weightedHaarOrthonormalBasis hp0 hp1 m)
        (cantorFrameOpRestrict p m).toLinearMap := by rfl

/-- Entries of `weightedHaarFrameMatrix` equal `⟪e_i, K_m e_j⟫`. -/
@[simp]
theorem weightedHaarFrameMatrix_apply {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ)
    (i j : WeightedHaarIdx m) :
    weightedHaarFrameMatrix hp0 hp1 m i j =
      ⟪weightedHaarFiniteUnit p m i, cantorFrameOp p m (weightedHaarFiniteUnit p m j)⟫_ℂ := by
  rw [weightedHaarFrameMatrix_def, LinearMap.toMatrixOrthonormal_apply_apply,
    Submodule.coe_inner, ContinuousLinearMap.coe_coe, coe_cantorFrameOpRestrict_apply,
    coe_weightedHaarOrthonormalBasis_apply, coe_weightedHaarOrthonormalBasis_apply]

/-- The matrix of `K_m|_{ℱ_m}` in the weighted Haar orthonormal basis is Hermitian
(self-adjoint). -/
theorem isHermitian_weightedHaarFrameMatrix {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    (weightedHaarFrameMatrix hp0 hp1 m).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, weightedHaarFrameMatrix_apply, weightedHaarFrameMatrix_apply,
    RCLike.star_def, inner_conj_symm]
  have hs := (isSelfAdjoint_cantorFrameOp p m).isSymmetric
    (weightedHaarFiniteUnit p m i) (weightedHaarFiniteUnit p m j)
  dsimp only [ContinuousLinearMap.coe_coe] at hs
  exact hs

/-- For `0 < p < 1` and `1 ≤ m`, `p = 1 / 2` is the unique parameter for which the matrix of
`K_m|_{ℱ_m}` is diagonal in the weighted Haar orthonormal basis. -/
theorem weightedHaarFiniteUnit_cantorFrameOp_diag_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    (∀ i j : WeightedHaarIdx m, i ≠ j →
      ⟪weightedHaarFiniteUnit p m i, cantorFrameOp p m (weightedHaarFiniteUnit p m j)⟫_ℂ = 0) ↔
      p = 1 / 2 := by
  constructor
  · intro hdiag
    have hm0 : 0 < m := hm
    let w₀ : cantorWordsLt m := ⟨[], by simp [hm0]⟩
    have h0 := hdiag (some w₀) none (by simp)
    rw [weightedHaarFiniteUnit_some, weightedHaarFiniteUnit_none, weightedHaarUnit_def,
      inner_smul_left, inner_weightedHaarVec_cantorFrameOp_rootVector hp0.le hp1.le
        (by simpa [w₀] using hm0)] at h0
    simp only [w₀, List.length_nil, Nat.sub_zero, cantorWordWeight_nil, one_pow, mul_one,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_eq_zero] at h0
    have hpos : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
    have hinv_ne : (Real.sqrt (p * (1 - p)))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hpos).ne'
    have hsum_pos : 0 < ∑ j ∈ Finset.range m, (cantorSqWeightParam p) ^ j := by
      refine Finset.sum_pos (fun j _ ↦ pow_pos (cantorSqWeightParam_pos p) j) ?_
      exact ⟨0, Finset.mem_range.mpr hm0⟩
    rcases mul_eq_zero.mp h0 with hinv | hprod
    · exact False.elim (hinv_ne hinv)
    · rcases mul_eq_zero.mp hprod with hleft | hsum
      · rcases mul_eq_zero.mp hleft with hp1p | h2p
        · exact False.elim (hpos.ne' hp1p)
        · linarith
      · exact False.elim (hsum_pos.ne' hsum)
  · rintro rfl i j hij
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (hij rfl)
      | some v =>
        rw [weightedHaarFiniteUnit_none, weightedHaarFiniteUnit_some, weightedHaarUnit_def,
          map_smul, inner_smul_right,
          inner_rootVector_cantorFrameOp_weightedHaarVec (by norm_num) (by norm_num)
            (mem_cantorWordsLt.mp v.2)]
        norm_num
    | some u =>
      cases j with
      | none =>
        rw [weightedHaarFiniteUnit_some, weightedHaarFiniteUnit_none, weightedHaarUnit_def,
          inner_smul_left,
          inner_weightedHaarVec_cantorFrameOp_rootVector (by norm_num) (by norm_num)
            (mem_cantorWordsLt.mp u.2)]
        norm_num
      | some v =>
        have huv : u.1 ≠ v.1 := fun h ↦ hij (congrArg some (Subtype.ext h))
        by_cases hpref1 : u.1 <+: v.1
        · rw [weightedHaarFiniteUnit_some, weightedHaarFiniteUnit_some, weightedHaarUnit_def,
            weightedHaarUnit_def, map_smul, inner_smul_left, inner_smul_right,
            inner_weightedHaarVec_cantorFrameOp_of_prefix_ne (by norm_num) (by norm_num) hpref1
              huv (mem_cantorWordsLt.mp v.2)]
          norm_num
        · by_cases hpref2 : v.1 <+: u.1
          · have hs := (isSelfAdjoint_cantorFrameOp (1 / 2) m).isSymmetric
              (weightedHaarUnit (1 / 2) u.1) (weightedHaarUnit (1 / 2) v.1)
            dsimp only [ContinuousLinearMap.coe_coe] at hs
            rw [weightedHaarFiniteUnit_some, weightedHaarFiniteUnit_some, ← hs, ← inner_conj_symm,
              weightedHaarUnit_def, weightedHaarUnit_def, map_smul, inner_smul_left,
              inner_smul_right,
              inner_weightedHaarVec_cantorFrameOp_of_prefix_ne (by norm_num) (by norm_num) hpref2
                huv.symm (mem_cantorWordsLt.mp u.2)]
            norm_num
          · exact inner_weightedHaarUnit_cantorFrameOp_eq_zero_of_not_comparable
              (by norm_num) (by norm_num) m (by push Not; exact ⟨hpref2, hpref1⟩)

/-- Matrix-diagonality reformulation: `weightedHaarFrameMatrix hp0 hp1 m` is diagonal if and only
if `p = 1 / 2` (`1 ≤ m`). -/
theorem isDiag_weightedHaarFrameMatrix_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {m : ℕ}
    (hm : 1 ≤ m) :
    (weightedHaarFrameMatrix hp0 hp1 m).IsDiag ↔ p = 1 / 2 := by
  simp only [Matrix.IsDiag, weightedHaarFrameMatrix_apply]
  exact weightedHaarFiniteUnit_cantorFrameOp_diag_iff hp0 hp1 hm

end FrameMatrixCoefficients

section FiltrationAndStructuralVanishing

/-- Level-`n` decomposition `D_n (E_n f) = ∑_{|u| = n} ⟪1_{C_u}, f⟫ 1_{C_u}` for `0 < p < 1`. -/
theorem cantorMassOp_cantorCondExp_apply {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ)
    (f : CantorL2 p) :
    cantorMassOp p n (cantorCondExp p n f) =
      ∑ u ∈ cantorWordsOfLen n, ⟪cantorIndicator p u, f⟫_ℂ • cantorIndicator p u := by
  rw [cantorCondExp_eq_sum hp0 hp1 n f, map_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [map_smul, cantorMassOp_cantorIndicator_of_len p (mem_cantorWordsOfLen.mp hu), smul_smul]
  have hne : (cantorWordWeight p u : ℂ) ≠ 0 := by
    exact_mod_cast (cantorWordWeight_pos hp0 hp1 u).ne'
  have hmul : (cantorWordWeight p u : ℂ)⁻¹ * ⟪cantorIndicator p u, f⟫_ℂ *
      (cantorWordWeight p u : ℂ) = ⟪cantorIndicator p u, f⟫_ℂ := by
    field_simp
  rw [hmul]

/-- Filtration representation `K_m = ∑_{n=0}^m D_n E_n` on `CantorL2 p` for `0 < p < 1` and
`m ≥ 0`. -/
theorem cantorFrameOp_eq_sum_massOp_comp_condExp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    cantorFrameOp p m =
      ∑ n ∈ Finset.range (m + 1), (cantorMassOp p n).comp (cantorCondExp p n) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [cantorFrameOp_apply, sum_cantorWordsUpTo_eq_sum_range, FunLike.coe_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, cantorMassOp_cantorCondExp_apply hp0 hp1 n f]

/-- `E_n h_w^{(p)} = 0` whenever `n ≤ w.length` (`0 ≤ p ≤ 1`). -/
theorem cantorCondExp_weightedHaarVec_of_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} {w : List Bool} (hn : n ≤ w.length) :
    cantorCondExp p n (weightedHaarVec p w) = 0 := by
  have hperp : ∀ g ∈ Submodule.span ℂ
      ((cantorWordsOfLen n : Set (List Bool)).image (cantorIndicator p)),
      ⟪g, weightedHaarVec p w⟫_ℂ = 0 := by
    intro g hg
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hg
    rintro _ ⟨u, hu, rfl⟩
    have hulen : u.length = n := mem_cantorWordsOfLen.mp (Finset.mem_coe.mp hu)
    have hnf : ¬ w ++ [false] <+: u := fun h ↦ by
      have hl := h.length_le; simp [hulen] at hl; omega
    have hnt : ¬ w ++ [true] <+: u := fun h ↦ by
      have hl := h.length_le; simp [hulen] at hl; omega
    rw [inner_cantorIndicator_weightedHaarVec hp0 hp1 u w]
    simp [hnf, hnt]
  have hmem : cantorCondExp p n (weightedHaarVec p w) ∈ Submodule.span ℂ
      ((cantorWordsOfLen n : Set (List Bool)).image (cantorIndicator p)) :=
    (mem_lpMeas_cantorSigmaAlg_iff p n _).mp (cantorCondExp_mem_lpMeas p n _)
  have hself : ⟪cantorCondExp p n (weightedHaarVec p w),
      cantorCondExp p n (weightedHaarVec p w)⟫_ℂ = 0 := by
    have hs := (isSelfAdjoint_cantorCondExp p n).isSymmetric
      (cantorCondExp p n (weightedHaarVec p w)) (weightedHaarVec p w)
    dsimp only [ContinuousLinearMap.coe_coe] at hs
    have hidem := isIdempotentElem_cantorCondExp p n
    rw [IsIdempotentElem, ContinuousLinearMap.mul_def] at hidem
    have hidem' := ContinuousLinearMap.ext_iff.mp hidem (weightedHaarVec p w)
    rw [ContinuousLinearMap.comp_apply] at hidem'
    rw [← hs, hidem']
    exact hperp _ hmem
  exact inner_self_eq_zero.mp hself

/-- `E_n h_w^{(p)} = h_w^{(p)}` whenever `w.length < n`. -/
theorem cantorCondExp_weightedHaarVec_of_gt (p : ℝ) {n : ℕ} {w : List Bool}
    (hn : w.length < n) :
    cantorCondExp p n (weightedHaarVec p w) = weightedHaarVec p w := by
  rw [weightedHaarVec_def, map_sub, map_smul, map_smul,
    cantorCondExp_cantorIndicator_of_len_le p (by simp; omega),
    cantorCondExp_cantorIndicator_of_len_le p (by simp; omega)]

/-- `E_n e_w = 0` whenever `n ≤ w.length` (`0 ≤ p ≤ 1`). -/
theorem cantorCondExp_weightedHaarUnit_of_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} {w : List Bool} (hn : n ≤ w.length) :
    cantorCondExp p n (weightedHaarUnit p w) = 0 := by
  rw [weightedHaarUnit_def, map_smul, cantorCondExp_weightedHaarVec_of_le hp0 hp1 hn, smul_zero]

/-- `E_n e_w = e_w` whenever `w.length < n`. -/
theorem cantorCondExp_weightedHaarUnit_of_gt (p : ℝ) {n : ℕ} {w : List Bool}
    (hn : w.length < n) :
    cantorCondExp p n (weightedHaarUnit p w) = weightedHaarUnit p w := by
  rw [weightedHaarUnit_def, map_smul, cantorCondExp_weightedHaarVec_of_gt p hn]

private lemma weightedHaarVec_ae_zero_outside_cylinder (p : ℝ) (w : List Bool) :
    ∀ᵐ x ∂(bernoulliCantorMeasure p),
      x ∉ cantorCylinder w → (weightedHaarVec p w : ℝ → ℂ) x = 0 := by
  filter_upwards [MeasureTheory.Lp.coeFn_sub
      (((1 - p : ℝ) : ℂ) • cantorIndicator p (w ++ [false]))
      ((p : ℂ) • cantorIndicator p (w ++ [true])),
    MeasureTheory.Lp.coeFn_smul ((1 - p : ℝ) : ℂ) (cantorIndicator p (w ++ [false])),
    MeasureTheory.Lp.coeFn_smul (p : ℂ) (cantorIndicator p (w ++ [true])),
    cantorIndicator_coeFn_ae p (w ++ [false]),
    cantorIndicator_coeFn_ae p (w ++ [true])] with x hsub hsm0 hsm1 hind0 hind1 hnot
  rw [weightedHaarVec_def, hsub, Pi.sub_apply, hsm0, hsm1, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, hind0, hind1]
  have hn0 : x ∉ cantorCylinder (w ++ [false]) :=
    fun hx ↦ hnot (cantorCylinder_subset_of_prefix ⟨[false], rfl⟩ hx)
  have hn1 : x ∉ cantorCylinder (w ++ [true]) :=
    fun hx ↦ hnot (cantorCylinder_subset_of_prefix ⟨[true], rfl⟩ hx)
  simp [hn0, hn1]

/-- Disjoint-cylinder support orthogonality `⟪h_u^{(p)}, D_n h_v^{(p)}⟫ = 0` for incomparable
words `u, v`. -/
theorem inner_weightedHaarVec_cantorMassOp_of_incomparable (p : ℝ) (n : ℕ) {u v : List Bool}
    (h1 : ¬ u <+: v) (h2 : ¬ v <+: u) :
    ⟪weightedHaarVec p u, cantorMassOp p n (weightedHaarVec p v)⟫_ℂ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hzero : (fun x ↦ ⟪(weightedHaarVec p u : ℝ → ℂ) x,
      (cantorMassOp p n (weightedHaarVec p v) : ℝ → ℂ) x⟫_ℂ) =ᵐ[bernoulliCantorMeasure p]
      fun _ ↦ (0 : ℂ) := by
    filter_upwards [weightedHaarVec_ae_zero_outside_cylinder p u,
      weightedHaarVec_ae_zero_outside_cylinder p v,
      cantorMassOp_apply_ae p n (weightedHaarVec p v)] with x hu hv hmass
    rw [hmass]
    by_cases hxu : x ∈ cantorCylinder u
    · have hxv : x ∉ cantorCylinder v := fun hx ↦
        (disjoint_cantorCylinder_of_incomparable h1 h2).le_bot ⟨hxu, hx⟩
      rw [hv hxv, mul_zero, inner_zero_right]
    · rw [hu hxu, inner_zero_left]
  rw [MeasureTheory.integral_congr_ae hzero, MeasureTheory.integral_zero]

/-- Structural proof of incomparable vanishing `⟪e_u, K_m e_v⟫ = 0` via the filtration formula
`K_m = ∑_{n=0}^m D_n E_n`, conditional expectation on `h_v^{(p)}`, and disjoint cylinder
supports. -/
theorem inner_weightedHaarUnit_cantorFrameOp_of_incomparable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) {u v : List Bool} (h1 : ¬ u <+: v) (h2 : ¬ v <+: u) :
    ⟪weightedHaarUnit p u, cantorFrameOp p m (weightedHaarUnit p v)⟫_ℂ = 0 := by
  have hvec : ⟪weightedHaarVec p u, cantorFrameOp p m (weightedHaarVec p v)⟫_ℂ = 0 := by
    rw [cantorFrameOp_eq_sum_massOp_comp_condExp hp0 hp1 m, FunLike.coe_sum,
      Finset.sum_apply, inner_sum]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [ContinuousLinearMap.comp_apply]
    by_cases hnv : n ≤ v.length
    · rw [cantorCondExp_weightedHaarVec_of_le hp0.le hp1.le hnv, map_zero, inner_zero_right]
    · rw [cantorCondExp_weightedHaarVec_of_gt p (Nat.lt_of_not_ge hnv)]
      exact inner_weightedHaarVec_cantorMassOp_of_incomparable p n h1 h2
  rw [weightedHaarUnit_def, weightedHaarUnit_def, map_smul, inner_smul_left, inner_smul_right,
    hvec, mul_zero, mul_zero]

end FiltrationAndStructuralVanishing

section NormalizedMatrixEntries

/-- Root diagonal matrix entry `⟪e_φ, K_m e_φ⟫ = ∑_{n=0}^m q^n` (`0 ≤ p ≤ 1`). -/
theorem inner_rootVector_cantorFrameOp_rootVector {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    ⟪rootVector p, cantorFrameOp p m (rootVector p)⟫_ℂ =
      ((∑ n ∈ Finset.range (m + 1), (cantorSqWeightParam p) ^ n : ℝ) : ℂ) := by
  rw [inner_cantorFrameOp_eq]
  have hterm : ∀ u ∈ cantorWordsUpTo m,
      ⟪rootVector p, cantorIndicator p u⟫_ℂ * ⟪cantorIndicator p u, rootVector p⟫_ℂ =
        (((cantorWordWeight p u) ^ 2 : ℝ) : ℂ) := fun u _ ↦ by
    rw [rootVector_def, inner_cantorIndicator_of_prefix hp0 hp1 List.nil_prefix,
      inner_cantorIndicator_of_prefix_symm hp0 hp1 List.nil_prefix]
    push_cast; ring
  rw [Finset.sum_congr rfl hterm]
  have hcast : (∑ u ∈ cantorWordsUpTo m, (((cantorWordWeight p u) ^ 2 : ℝ) : ℂ)) =
      ((∑ u ∈ cantorWordsUpTo m, (cantorWordWeight p u) ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, sum_cantorWordsUpTo_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [sum_cantorWordWeight_sq_len, cantorSqWeightParam_def]

/-- Normalized root-difference entry `⟪e_w, K_m e_φ⟫ = (2 p - 1) √(p (1 - p)) r_w^3 G_w` for
`0 < p < 1` and `w.length < m`. -/
theorem inner_weightedHaarUnit_cantorFrameOp_rootVector {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {m : ℕ} {w : List Bool} (hw : w.length < m) :
    ⟪weightedHaarUnit p w, cantorFrameOp p m (rootVector p)⟫_ℂ =
      (((2 * p - 1) * Real.sqrt (p * (1 - p)) * (Real.sqrt (cantorWordWeight p w)) ^ 3 *
        ∑ j ∈ Finset.range (m - w.length), (cantorSqWeightParam p) ^ j : ℝ) : ℂ) := by
  rw [weightedHaarUnit_def, inner_smul_left, Complex.conj_ofReal,
    inner_weightedHaarVec_cantorFrameOp_rootVector hp0.le hp1.le hw, ← Complex.ofReal_mul]
  congr 1
  set a := p * (1 - p)
  set μ := cantorWordWeight p w
  set G := ∑ j ∈ Finset.range (m - w.length), (cantorSqWeightParam p) ^ j
  have ha : 0 < a := mul_pos hp0 (sub_pos.mpr hp1)
  have hμ : 0 < μ := cantorWordWeight_pos hp0 hp1 w
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  rw [Real.sqrt_mul ha.le μ]
  have ha_sq : a = (Real.sqrt a) ^ 2 := (Real.sq_sqrt ha.le).symm
  have hμ_sq : μ = (Real.sqrt μ) ^ 2 := (Real.sq_sqrt hμ.le).symm
  nth_rw 2 [ha_sq]
  nth_rw 2 [hμ_sq]
  have hsa_ne : Real.sqrt a ≠ 0 := hsa.ne'
  have hsμ_ne : Real.sqrt μ ≠ 0 := hsμ.ne'
  field_simp

/-- Symmetry form `⟪e_φ, K_m e_w⟫` of the normalized root-difference coupling (`0 < p < 1`,
`w.length < m`). -/
theorem inner_rootVector_cantorFrameOp_weightedHaarUnit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {m : ℕ} {w : List Bool} (hw : w.length < m) :
    ⟪rootVector p, cantorFrameOp p m (weightedHaarUnit p w)⟫_ℂ =
      (((2 * p - 1) * Real.sqrt (p * (1 - p)) * (Real.sqrt (cantorWordWeight p w)) ^ 3 *
        ∑ j ∈ Finset.range (m - w.length), (cantorSqWeightParam p) ^ j : ℝ) : ℂ) := by
  have hs := (isSelfAdjoint_cantorFrameOp p m).isSymmetric (weightedHaarUnit p w) (rootVector p)
  dsimp only [ContinuousLinearMap.coe_coe] at hs
  rw [← inner_conj_symm, hs, inner_weightedHaarUnit_cantorFrameOp_rootVector hp0 hp1 hw,
    Complex.conj_ofReal]

/-- Normalized diagonal difference entry `⟪e_w, K_m e_w⟫ = 2 p (1 - p) r_w^2 G_w` for `0 < p < 1`
and `w.length < m`. -/
theorem inner_weightedHaarUnit_cantorFrameOp_self {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {m : ℕ} {w : List Bool} (hw : w.length < m) :
    ⟪weightedHaarUnit p w, cantorFrameOp p m (weightedHaarUnit p w)⟫_ℂ =
      ((2 * p * (1 - p) * (Real.sqrt (cantorWordWeight p w)) ^ 2 *
        ∑ j ∈ Finset.range (m - w.length), (cantorSqWeightParam p) ^ j : ℝ) : ℂ) := by
  rw [weightedHaarUnit_def, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_weightedHaarVec_cantorFrameOp_self hp0.le hp1.le hw, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  congr 1
  set a := p * (1 - p)
  set μ := cantorWordWeight p w
  set G := ∑ j ∈ Finset.range (m - w.length), (cantorSqWeightParam p) ^ j
  have ha : 0 < a := mul_pos hp0 (sub_pos.mpr hp1)
  have hμ : 0 < μ := cantorWordWeight_pos hp0 hp1 w
  have ha_ne : a ≠ 0 := ha.ne'
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hsa_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsμ_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  rw [Real.sqrt_mul ha.le μ]
  have hinv_sq : (Real.sqrt a * Real.sqrt μ)⁻¹ *
      ((Real.sqrt a * Real.sqrt μ)⁻¹ * (2 * p ^ 2 * (1 - p) ^ 2 * μ ^ 2 * G)) =
      2 * a * μ * G := by
    have hp2 : 2 * p ^ 2 * (1 - p) ^ 2 = 2 * a ^ 2 := by dsimp [a]; ring
    rw [hp2]
    have ha_sq : a = (Real.sqrt a) ^ 2 := (Real.sq_sqrt ha.le).symm
    have hμ_sq : μ = (Real.sqrt μ) ^ 2 := (Real.sq_sqrt hμ.le).symm
    nth_rw 3 [ha_sq]
    nth_rw 3 [hμ_sq]
    nth_rw 4 [ha_sq]
    nth_rw 4 [hμ_sq]
    field_simp
  rw [hinv_sq, Real.sq_sqrt hμ.le]
  dsimp [a]
  ring

/-- Simplified form `⟪e_w, K_m e_w⟫ = 2 p (1 - p) μ_p(C_w) G_w` for `0 < p < 1` and
`w.length < m`. -/
theorem inner_weightedHaarUnit_cantorFrameOp_self_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {m : ℕ} {w : List Bool} (hw : w.length < m) :
    ⟪weightedHaarUnit p w, cantorFrameOp p m (weightedHaarUnit p w)⟫_ℂ =
      ((2 * p * (1 - p) * cantorWordWeight p w *
        ∑ j ∈ Finset.range (m - w.length), (cantorSqWeightParam p) ^ j : ℝ) : ℂ) := by
  rw [inner_weightedHaarUnit_cantorFrameOp_self hp0 hp1 hw,
    Real.sq_sqrt (cantorWordWeight_nonneg hp0.le hp1.le w)]

/-- Normalized off-diagonal entry `⟪e_u, K_m e_v⟫ = σ(u, v) (2 p - 1) (r_v^3 / r_u) G_v` when `u`
is a proper prefix of `v` (`u <+: v`, `u ≠ v`, `v.length < m`). -/
theorem inner_weightedHaarUnit_cantorFrameOp_of_prefix_ne {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {m : ℕ} {u v : List Bool} (huv : u <+: v) (hne : u ≠ v) (hv : v.length < m) :
    ⟪weightedHaarUnit p u, cantorFrameOp p m (weightedHaarUnit p v)⟫_ℂ =
      ((weightedHaarBranchSign p u v * (2 * p - 1) *
        ((Real.sqrt (cantorWordWeight p v)) ^ 3 / Real.sqrt (cantorWordWeight p u)) *
        ∑ j ∈ Finset.range (m - v.length), (cantorSqWeightParam p) ^ j : ℝ) : ℂ) := by
  rw [weightedHaarUnit_def, weightedHaarUnit_def, map_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal,
    inner_weightedHaarVec_cantorFrameOp_of_prefix_ne hp0.le hp1.le huv hne hv,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  set a := p * (1 - p)
  set μu := cantorWordWeight p u
  set μv := cantorWordWeight p v
  set Gv := ∑ j ∈ Finset.range (m - v.length), (cantorSqWeightParam p) ^ j
  have ha : 0 < a := mul_pos hp0 (sub_pos.mpr hp1)
  have hμu : 0 < μu := cantorWordWeight_pos hp0 hp1 u
  have hμv : 0 < μv := cantorWordWeight_pos hp0 hp1 v
  have hsa_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsμu_ne : Real.sqrt μu ≠ 0 := (Real.sqrt_pos.mpr hμu).ne'
  have hsμv_ne : Real.sqrt μv ≠ 0 := (Real.sqrt_pos.mpr hμv).ne'
  rw [Real.sqrt_mul ha.le μu, Real.sqrt_mul ha.le μv]
  have ha_sq : a = (Real.sqrt a) ^ 2 := (Real.sq_sqrt ha.le).symm
  have hμv_sq : μv = (Real.sqrt μv) ^ 2 := (Real.sq_sqrt hμv.le).symm
  have hp_a : p * (1 - p) * weightedHaarBranchSign p u v =
      (Real.sqrt a) ^ 2 * weightedHaarBranchSign p u v := by
    rw [← ha_sq]
  rw [hp_a]
  nth_rw 2 [hμv_sq]
  field_simp

/-- Normalized off-diagonal entry `⟪e_u, K_m e_v⟫` when `v` begins with `u ++ [false]`
(`0 < p < 1`, `v.length < m`). -/
theorem inner_weightedHaarUnit_cantorFrameOp_of_append_false_prefix {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {m : ℕ} {u v : List Bool} (huv : u ++ [false] <+: v) (hv : v.length < m) :
    ⟪weightedHaarUnit p u, cantorFrameOp p m (weightedHaarUnit p v)⟫_ℂ =
      (((1 - p) * (2 * p - 1) *
        ((Real.sqrt (cantorWordWeight p v)) ^ 3 / Real.sqrt (cantorWordWeight p u)) *
        ∑ j ∈ Finset.range (m - v.length), (cantorSqWeightParam p) ^ j : ℝ) : ℂ) := by
  have hpref : u <+: v := (List.prefix_append u [false]).trans huv
  have hne : u ≠ v := fun h ↦ by have hl := huv.length_le; subst h; simp at hl
  rw [inner_weightedHaarUnit_cantorFrameOp_of_prefix_ne hp0 hp1 hpref hne hv,
    weightedHaarBranchSign_of_append_false_prefix p huv]

/-- Normalized off-diagonal entry `⟪e_u, K_m e_v⟫` when `v` begins with `u ++ [true]`
(`0 < p < 1`, `v.length < m`). -/
theorem inner_weightedHaarUnit_cantorFrameOp_of_append_true_prefix {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {m : ℕ} {u v : List Bool} (huv : u ++ [true] <+: v) (hv : v.length < m) :
    ⟪weightedHaarUnit p u, cantorFrameOp p m (weightedHaarUnit p v)⟫_ℂ =
      ((-p * (2 * p - 1) *
        ((Real.sqrt (cantorWordWeight p v)) ^ 3 / Real.sqrt (cantorWordWeight p u)) *
        ∑ j ∈ Finset.range (m - v.length), (cantorSqWeightParam p) ^ j : ℝ) : ℂ) := by
  have hpref : u <+: v := (List.prefix_append u [true]).trans huv
  have hne : u ≠ v := fun h ↦ by have hl := huv.length_le; subst h; simp at hl
  rw [inner_weightedHaarUnit_cantorFrameOp_of_prefix_ne hp0 hp1 hpref hne hv,
    weightedHaarBranchSign_of_append_true_prefix p huv]

/-- Reverse proper-prefix normalized off-diagonal entry `⟪e_u, K_m e_v⟫` when `v` is a proper
prefix of `u` (`v <+: u`, `v ≠ u`, `u.length < m`), obtained by self-adjointness. -/
theorem inner_weightedHaarUnit_cantorFrameOp_of_prefix_ne_symm {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {m : ℕ} {u v : List Bool} (hvu : v <+: u) (hne : v ≠ u) (hu : u.length < m) :
    ⟪weightedHaarUnit p u, cantorFrameOp p m (weightedHaarUnit p v)⟫_ℂ =
      ((weightedHaarBranchSign p v u * (2 * p - 1) *
        ((Real.sqrt (cantorWordWeight p u)) ^ 3 / Real.sqrt (cantorWordWeight p v)) *
        ∑ j ∈ Finset.range (m - u.length), (cantorSqWeightParam p) ^ j : ℝ) : ℂ) := by
  have hs := (isSelfAdjoint_cantorFrameOp p m).isSymmetric
    (weightedHaarUnit p v) (weightedHaarUnit p u)
  dsimp only [ContinuousLinearMap.coe_coe] at hs
  rw [← inner_conj_symm, hs,
    inner_weightedHaarUnit_cantorFrameOp_of_prefix_ne hp0 hp1 hvu hne hu, Complex.conj_ofReal]

/-- Every entry of `weightedHaarFrameMatrix hp0 hp1 m` is real (invariant under `star`), so the
matrix is symmetric (`Aᵀ = A`). -/
theorem isSymm_weightedHaarFrameMatrix {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    (weightedHaarFrameMatrix hp0 hp1 m).IsSymm := by
  have hreal : ∀ i j : WeightedHaarIdx m,
      star (weightedHaarFrameMatrix hp0 hp1 m i j) = weightedHaarFrameMatrix hp0 hp1 m i j := by
    intro i j
    rw [weightedHaarFrameMatrix_apply]
    cases i with
    | none =>
      cases j with
      | none =>
        rw [weightedHaarFiniteUnit_none,
          inner_rootVector_cantorFrameOp_rootVector hp0.le hp1.le m]
        simp
      | some v =>
        rw [weightedHaarFiniteUnit_none, weightedHaarFiniteUnit_some,
          inner_rootVector_cantorFrameOp_weightedHaarUnit hp0 hp1 (mem_cantorWordsLt.mp v.2)]
        simp
    | some u =>
      cases j with
      | none =>
        rw [weightedHaarFiniteUnit_some, weightedHaarFiniteUnit_none,
          inner_weightedHaarUnit_cantorFrameOp_rootVector hp0 hp1 (mem_cantorWordsLt.mp u.2)]
        simp
      | some v =>
        rw [weightedHaarFiniteUnit_some, weightedHaarFiniteUnit_some]
        by_cases huv : u.1 = v.1
        · rw [huv, inner_weightedHaarUnit_cantorFrameOp_self hp0 hp1 (mem_cantorWordsLt.mp v.2)]
          simp
        · by_cases hpref1 : u.1 <+: v.1
          · rw [inner_weightedHaarUnit_cantorFrameOp_of_prefix_ne hp0 hp1 hpref1 huv
              (mem_cantorWordsLt.mp v.2)]
            simp
          · by_cases hpref2 : v.1 <+: u.1
            · rw [inner_weightedHaarUnit_cantorFrameOp_of_prefix_ne_symm hp0 hp1 hpref2
                (Ne.symm huv) (mem_cantorWordsLt.mp u.2)]
              simp
            · rw [inner_weightedHaarUnit_cantorFrameOp_of_incomparable hp0 hp1 m hpref1 hpref2]
              simp
  ext i j
  rw [Matrix.transpose_apply, ← hreal j i, ← Matrix.conjTranspose_apply,
    (isHermitian_weightedHaarFrameMatrix hp0 hp1 m).eq]

end NormalizedMatrixEntries

end Papers.arxiv_2604_04257
