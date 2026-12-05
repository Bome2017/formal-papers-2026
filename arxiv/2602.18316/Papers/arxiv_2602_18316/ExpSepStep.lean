module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azem Adibelli and István Tomon, "Ramsey
   theory of low-degree semialgebraic relations", arXiv:2602.18316 (v1),
   https://arxiv.org/abs/2602.18316v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18316.Defs
public import Papers.arxiv_2602_18316.TupleFunctions
public import Papers.arxiv_2602_18316.ExponentialSeq
public import Papers.arxiv_2602_18316.ExtremalCombinatorics

/-!
# Partial-Evaluation Diagonal Regularization Step for Tuple Functions

This module formalizes the middle-coordinate tuple splicing API, the `(k, m)`-property
(`HasKMProperty`) for partial evaluations of `D`-tuple functions, and the single inductive step
(`S_ℓ → S_{ℓ+1}`, `φ_ℓ → φ_{ℓ+1}`) of simultaneous diagonal partial-evaluation regularization
from Section 5.2 of Azem Adibelli and István Tomon, *Ramsey theory of low-degree semialgebraic
relations* (`arXiv:2602.18316v1`), under standard Lean axioms.

## Main declarations

- `midTupleEmb`, `midTupleEmb_def`, `midTupleEmb_apply_lt`, `midTupleEmb_apply_eq`,
  `midTupleEmb_apply_gt`, `midTupleEmb_trans`, `partialEval_midTupleEmb_eq_sum`.
- `HasKMProperty`, `hasKMProperty_def`, `hasKMProperty_iff`, `HasKMProperty.comp_orderEmbedding`,
  `HasKMProperty.restrictTupleFun`, `hasKMProperty_zeroFun`, `HasKMProperty.sub_of_indepOfCoord`,
  `hasKMProperty_of_subsingleton`, `tupleEquiv_zero_of_subsingleton`.
- `exists_stageA_step`.

## Source correspondence

- `semialgebraic.tex`:
  - Section 5.2, `\label{lemma:exp_sep_general}` (lines 407–452): `exists_stageA_step`.
  - Section 5.2 (lines 459–463): `(k, m)`-property (`HasKMProperty`).
-/

public section

namespace Papers.arxiv_2602_18316

/-! ### Middle-coordinate tuple splicing -/

section MidTuple

/-- Splice an ordered `p`-tuple `a`, a middle element `b`, and an ordered `q`-tuple `c` satisfying
`a i < b < c j` into an ordered `n`-tuple (`p + 1 + q = n`). -/
def midTupleEmb {W : Type*} [LinearOrder W] {p q n : ℕ} (hn : p + 1 + q = n)
    (a : Fin p ↪o W) (b : W) (c : Fin q ↪o W)
    (hab : ∀ i : Fin p, a i < b) (hbc : ∀ j : Fin q, b < c j) : Fin n ↪o W :=
  OrderEmbedding.ofStrictMono
    (fun idx ↦
      if hlt : idx.1 < p then a ⟨idx.1, hlt⟩
      else if _heq : idx.1 = p then b
      else c ⟨idx.1 - (p + 1), by omega⟩)
    (fun i₁ i₂ hij ↦ by
      have hlt_val : i₁.1 < i₂.1 := hij
      dsimp only
      split_ifs with h1 _ h3 _ _ _ _ _
      · exact a.strictMono (by change i₁.1 < i₂.1; omega)
      · exact hab ⟨i₁.1, h1⟩
      · exact (hab ⟨i₁.1, h1⟩).trans (hbc ⟨i₂.1 - (p + 1), by omega⟩)
      · omega
      · omega
      · exact hbc ⟨i₂.1 - (p + 1), by omega⟩
      · omega
      · omega
      · exact c.strictMono (by change i₁.1 - (p + 1) < i₂.1 - (p + 1); omega))

/-- Definitional unfolding of `midTupleEmb`. -/
theorem midTupleEmb_def {W : Type*} [LinearOrder W] {p q n : ℕ} (hn : p + 1 + q = n)
    (a : Fin p ↪o W) (b : W) (c : Fin q ↪o W)
    (hab : ∀ i : Fin p, a i < b) (hbc : ∀ j : Fin q, b < c j) :
    (midTupleEmb hn a b c hab hbc : Fin n → W) =
      fun idx ↦
        if hlt : idx.1 < p then a ⟨idx.1, hlt⟩
        else if _heq : idx.1 = p then b
        else c ⟨idx.1 - (p + 1), by omega⟩ := by rfl

/-- Evaluating `midTupleEmb` at an index `idx.1 < p` recovers `a`. -/
theorem midTupleEmb_apply_lt {W : Type*} [LinearOrder W] {p q n : ℕ} (hn : p + 1 + q = n)
    (a : Fin p ↪o W) (b : W) (c : Fin q ↪o W)
    (hab : ∀ i : Fin p, a i < b) (hbc : ∀ j : Fin q, b < c j)
    {idx : Fin n} (hlt : idx.1 < p) :
    midTupleEmb hn a b c hab hbc idx = a ⟨idx.1, hlt⟩ := by
  rw [midTupleEmb_def]; simp [hlt]

/-- Evaluating `midTupleEmb` at index `idx.1 = p` recovers `b`. -/
theorem midTupleEmb_apply_eq {W : Type*} [LinearOrder W] {p q n : ℕ} (hn : p + 1 + q = n)
    (a : Fin p ↪o W) (b : W) (c : Fin q ↪o W)
    (hab : ∀ i : Fin p, a i < b) (hbc : ∀ j : Fin q, b < c j)
    {idx : Fin n} (heq : idx.1 = p) :
    midTupleEmb hn a b c hab hbc idx = b := by
  rw [midTupleEmb_def]; simp [heq]

/-- Evaluating `midTupleEmb` at an index `p < idx.1` recovers `c`. -/
theorem midTupleEmb_apply_gt {W : Type*} [LinearOrder W] {p q n : ℕ} (hn : p + 1 + q = n)
    (a : Fin p ↪o W) (b : W) (c : Fin q ↪o W)
    (hab : ∀ i : Fin p, a i < b) (hbc : ∀ j : Fin q, b < c j)
    {idx : Fin n} (hgt : p < idx.1) :
    midTupleEmb hn a b c hab hbc idx = c ⟨idx.1 - (p + 1), by omega⟩ := by
  rw [midTupleEmb_def]
  simp [show ¬ idx.1 < p by omega, show idx.1 ≠ p by omega]

/-- Postcomposing `midTupleEmb` with an order embedding `ι : W ↪o V` distributes over `a, b, c`. -/
theorem midTupleEmb_trans {W V : Type*} [LinearOrder W] [LinearOrder V] {p q n : ℕ}
    (hn : p + 1 + q = n) (a : Fin p ↪o W) (b : W) (c : Fin q ↪o W)
    (hab : ∀ i : Fin p, a i < b) (hbc : ∀ j : Fin q, b < c j) (ι : W ↪o V) :
    (midTupleEmb hn a b c hab hbc).trans ι =
      midTupleEmb hn (a.trans ι) (ι b) (c.trans ι)
        (fun i ↦ lt_of_eq_of_lt (RelEmbedding.trans_apply a ι i) (ι.lt_iff_lt.mpr (hab i)))
        (fun j ↦ lt_of_lt_of_eq (ι.lt_iff_lt.mpr (hbc j))
          (RelEmbedding.trans_apply c ι j).symm) := by
  refine RelEmbedding.ext fun idx ↦ ?_; rw [RelEmbedding.trans_apply]
  by_cases hlt : idx.1 < p
  · rw [midTupleEmb_apply_lt hn _ _ _ _ _ hlt, midTupleEmb_apply_lt hn _ _ _ _ _ hlt,
      RelEmbedding.trans_apply]
  · by_cases heq : idx.1 = p
    · rw [midTupleEmb_apply_eq hn _ _ _ _ _ heq, midTupleEmb_apply_eq hn _ _ _ _ _ heq]
    · have hgt : p < idx.1 := by omega
      rw [midTupleEmb_apply_gt hn _ _ _ _ _ hgt, midTupleEmb_apply_gt hn _ _ _ _ _ hgt,
        RelEmbedding.trans_apply]

private lemma append_snoc_eq_midTupleEmb {W : Type*} [LinearOrder W] {l r n : ℕ}
    (hn : l + 1 + r = n) (a : Fin l ↪o W) (b : W) (c : Fin r ↪o W)
    (hab : ∀ i : Fin l, a i < b) (hbc : ∀ j : Fin r, b < c j)
    (habc : ∀ (i : Fin (l + 1)) (j : Fin r), snocOrderEmb a b hab i < c j) :
    subTuple (appendOrderEmb (snocOrderEmb a b hab) c habc)
        (Fin.castOrderIso (by omega : n = (l + 1) + r)).toOrderEmbedding =
      midTupleEmb hn a b c hab hbc := by
  ext idx; rw [subTuple_apply, OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply]
  by_cases hlt : idx.1 < l
  · rw [midTupleEmb_apply_lt hn a b c hab hbc hlt]
    rw [show Fin.cast (by omega : n = (l + 1) + r) idx = Fin.castAdd r (Fin.castSucc ⟨idx.1, hlt⟩)
      from Fin.ext rfl, appendOrderEmb_castAdd, snocOrderEmb_castSucc]
  · by_cases heq : idx.1 = l
    · rw [midTupleEmb_apply_eq hn a b c hab hbc heq]
      rw [show Fin.cast (by omega : n = (l + 1) + r) idx = Fin.castAdd r (Fin.last l)
        from by ext; simp [heq], appendOrderEmb_castAdd, snocOrderEmb_last]
    · have hgt : l < idx.1 := by omega
      rw [midTupleEmb_apply_gt hn a b c hab hbc hgt]
      rw [show Fin.cast (by omega : n = (l + 1) + r) idx =
          Fin.natAdd (l + 1) ⟨idx.1 - (l + 1), by omega⟩ from by
          ext; simp only [Fin.val_cast, Fin.val_natAdd]; omega, appendOrderEmb_natAdd]

/-- Expanded hypercube sum for `partialEval (l + 1)` on `midTupleEmb hn a b c hab hbc`. -/
theorem partialEval_midTupleEmb_eq_sum {W : Type*} [LinearOrder W] {D l : ℕ} (hl : l + 1 ≤ D)
    (φ : (Fin D ↪o W) → ℝ) (a : Fin l ↪o W) (b : W) (c : Fin (2 * (D - (l + 1))) ↪o W)
    (hab : ∀ i : Fin l, a i < b) (hbc : ∀ j : Fin (2 * (D - (l + 1))), b < c j) :
    partialEval (l + 1) hl φ
        (midTupleEmb (by omega : l + 1 + 2 * (D - (l + 1)) = 2 * D - (l + 1)) a b c hab hbc) =
      ∑ ε : Fin (D - (l + 1)) → Fin 2, (-1 : ℝ) ^ (∑ j : Fin (D - (l + 1)), (ε j).1) *
        φ (midTupleEmb (by omega : l + 1 + (D - (l + 1)) = D) a b
            (subTuple c (cubeCornerEmb ε)) hab
            (fun j ↦ by rw [subTuple_apply]; exact hbc _)) := by
  have habc : ∀ (i : Fin (l + 1)) (j : Fin (2 * (D - (l + 1)))),
      snocOrderEmb a b hab i < c j := fun i j ↦ by
    induction i using Fin.lastCases with
    | last => rw [snocOrderEmb_last]; exact hbc j
    | cast u => rw [snocOrderEmb_castSucc]; exact (hab u).trans (hbc j)
  rw [← append_snoc_eq_midTupleEmb _ a b c hab hbc habc,
    partialEval_append_eq_sum hl φ (snocOrderEmb a b hab) c habc]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  congr 2
  exact append_snoc_eq_midTupleEmb _ a b (subTuple c (cubeCornerEmb ε)) hab
    (fun j ↦ by rw [subTuple_apply]; exact hbc _) _

end MidTuple

/-! ### The `(k, m)`-property for partial evaluations -/

section KMProperty

/-- A function `σ : (Fin D ↪o W) → ℝ` satisfies the `(k, m)`-property (`1 ≤ m ≤ k ≤ D`) of
sequence type `τ : SeqType` if for every prefix `a : Fin (m - 1) ↪o W` and suffix
`c : Fin (2 * D - k - m) ↪o W`, the middle-coordinate slice `b ↦ partialEval k hk σ (a, b, c)`
on `{b : W // (∀ i, a i < b) ∧ (∀ j, b < c j)}` is weakly-exponential of type `τ`. -/
def HasKMProperty {W : Type*} [LinearOrder W] {D : ℕ} (k m : ℕ)
    (hm : 1 ≤ m) (hmk : m ≤ k) (hk : k ≤ D) (τ : SeqType) (σ : (Fin D ↪o W) → ℝ) : Prop :=
  ∀ (a : Fin (m - 1) ↪o W) (c : Fin (2 * D - k - m) ↪o W),
    IsWeaklyExponentialSeq τ
      (fun b : {b : W // (∀ i : Fin (m - 1), a i < b) ∧ (∀ j : Fin (2 * D - k - m), b < c j)} ↦
        partialEval k hk σ
          (midTupleEmb (by omega : (m - 1) + 1 + (2 * D - k - m) = 2 * D - k)
            a b.1 c b.2.1 b.2.2))

/-- Definitional unfolding of `HasKMProperty`. -/
theorem hasKMProperty_def {W : Type*} [LinearOrder W] {D : ℕ} (k m : ℕ)
    (hm : 1 ≤ m) (hmk : m ≤ k) (hk : k ≤ D) (τ : SeqType) (σ : (Fin D ↪o W) → ℝ) :
    HasKMProperty k m hm hmk hk τ σ =
      ∀ (a : Fin (m - 1) ↪o W) (c : Fin (2 * D - k - m) ↪o W),
        IsWeaklyExponentialSeq τ
          (fun b : {b : W // (∀ i : Fin (m - 1), a i < b) ∧
              (∀ j : Fin (2 * D - k - m), b < c j)} ↦
            partialEval k hk σ
              (midTupleEmb (by omega : (m - 1) + 1 + (2 * D - k - m) = 2 * D - k)
                a b.1 c b.2.1 b.2.2)) := by rfl

@[simp, grind =]
theorem hasKMProperty_iff {W : Type*} [LinearOrder W] {D k m : ℕ}
    {hm : 1 ≤ m} {hmk : m ≤ k} {hk : k ≤ D} {τ : SeqType} {σ : (Fin D ↪o W) → ℝ} :
    HasKMProperty k m hm hmk hk τ σ ↔
      ∀ (a : Fin (m - 1) ↪o W) (c : Fin (2 * D - k - m) ↪o W),
        IsWeaklyExponentialSeq τ
          (fun b : {b : W // (∀ i : Fin (m - 1), a i < b) ∧
              (∀ j : Fin (2 * D - k - m), b < c j)} ↦
            partialEval k hk σ
              (midTupleEmb (by omega : (m - 1) + 1 + (2 * D - k - m) = 2 * D - k)
                a b.1 c b.2.1 b.2.2)) := Iff.rfl

/-- Precomposing along an order embedding `ι : W' ↪o W` preserves `HasKMProperty`. -/
theorem HasKMProperty.comp_orderEmbedding {W W' : Type*} [LinearOrder W] [LinearOrder W']
    {D k m : ℕ} {hm : 1 ≤ m} {hmk : m ≤ k} {hk : k ≤ D} {τ : SeqType} {σ : (Fin D ↪o W) → ℝ}
    (hσ : HasKMProperty k m hm hmk hk τ σ) (ι : W' ↪o W) :
    HasKMProperty k m hm hmk hk τ (fun x : Fin D ↪o W' ↦ σ (x.trans ι)) := by
  rw [hasKMProperty_iff]
  intro a c
  let emb : {b : W' // (∀ i, a i < b) ∧ (∀ j, b < c j)} ↪o
      {b : W // (∀ i, (a.trans ι) i < b) ∧ (∀ j, b < (c.trans ι) j)} :=
    OrderEmbedding.ofStrictMono
      (fun b ↦ ⟨ι b.1, fun i ↦ ι.strictMono (b.2.1 i), fun j ↦ ι.strictMono (b.2.2 j)⟩)
      (fun b₁ b₂ hlt ↦ ι.strictMono hlt)
  have hslice := (hasKMProperty_iff.mp hσ (a.trans ι) (c.trans ι)).comp_orderEmbedding emb
  convert hslice using 1
  ext b
  rw [partialEval_comp_orderEmbedding hk σ ι, midTupleEmb_trans]
  rfl

/-- Restricting `σ` to `S : Finset W` via `restrictTupleFun` preserves `HasKMProperty`. -/
theorem HasKMProperty.restrictTupleFun {W : Type*} [LinearOrder W] {D k m : ℕ}
    {hm : 1 ≤ m} {hmk : m ≤ k} {hk : k ≤ D} {τ : SeqType} {σ : (Fin D ↪o W) → ℝ}
    (hσ : HasKMProperty k m hm hmk hk τ σ) (S : Finset W) :
    HasKMProperty k m hm hmk hk τ (Papers.arxiv_2602_18316.restrictTupleFun σ S) := by
  simpa only [restrictTupleFun_def] using hσ.comp_orderEmbedding (finsetSubtypeEmb S)

/-- The zero tuple function satisfies `HasKMProperty` of every sequence type `τ`. -/
theorem hasKMProperty_zeroFun {W : Type*} [LinearOrder W] {D k m : ℕ}
    (hm : 1 ≤ m) (hmk : m ≤ k) (hk : k ≤ D) (τ : SeqType) :
    HasKMProperty k m hm hmk hk τ (0 : (Fin D ↪o W) → ℝ) := by
  rw [hasKMProperty_iff]
  intro a c
  have h0 : (fun b : {b : W // (∀ i, a i < b) ∧ (∀ j, b < c j)} ↦
      partialEval k hk (0 : (Fin D ↪o W) → ℝ)
        (midTupleEmb (by omega) a b.1 c b.2.1 b.2.2)) = 0 := by
    ext b; exact partialEval_zeroFun hk _
  rw [h0]; exact isWeaklyExponentialSeq_zero τ

/-- Subtracting a tuple function `θ` independent of coordinate `idx` with `k ≤ idx.1` preserves
`HasKMProperty` at `(k, m)`. -/
theorem HasKMProperty.sub_of_indepOfCoord {W : Type*} [LinearOrder W] {D k m : ℕ}
    {hm : 1 ≤ m} {hmk : m ≤ k} {hk : k ≤ D} {τ : SeqType} {σ θ : (Fin D ↪o W) → ℝ}
    {idx : Fin D} (hσ : HasKMProperty k m hm hmk hk τ σ) (hθ : IndepOfCoord θ idx)
    (hkl : k ≤ idx.1) : HasKMProperty k m hm hmk hk τ (σ - θ) := by
  rw [hasKMProperty_iff]
  intro a c
  have hEq : (fun b : {b : W // (∀ i, a i < b) ∧ (∀ j, b < c j)} ↦
      partialEval k hk (σ - θ) (midTupleEmb (by omega) a b.1 c b.2.1 b.2.2)) =
    fun b ↦ partialEval k hk σ (midTupleEmb (by omega) a b.1 c b.2.1 b.2.2) := by
    ext b
    rw [partialEval_sub, partialEval_eq_zero_of_indepOfCoord hk hθ hkl, sub_zero]
  rw [hEq]
  exact hasKMProperty_iff.mp hσ a c

private lemma isWeaklyExponentialSeq_of_isEmpty {B : Type*} [LinearOrder B] [IsEmpty B]
    (τ : SeqType) (f : B → ℝ) : IsWeaklyExponentialSeq τ f := by
  have h0 : f = 0 := funext fun b ↦ IsEmpty.elim ‹IsEmpty B› b
  rw [h0]; exact isWeaklyExponentialSeq_zero τ

/-- When `2 ≤ D` and `W` is a subsingleton, every tuple function `σ : (Fin D ↪o W) → ℝ` vacuously
satisfies `HasKMProperty` of any sequence type `τ`. -/
theorem hasKMProperty_of_subsingleton {W : Type*} [LinearOrder W] [Subsingleton W]
    {D k m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m) (hmk : m ≤ k) (hk : k ≤ D)
    (τ : SeqType) (σ : (Fin D ↪o W) → ℝ) :
    HasKMProperty k m hm hmk hk τ σ := by
  rw [hasKMProperty_iff]
  intro a c
  have hempty : IsEmpty {b : W // (∀ i, a i < b) ∧ (∀ j, b < c j)} := ⟨fun b ↦ by
    by_cases hm2 : 2 ≤ m
    · exact absurd (Subsingleton.elim (a ⟨0, by omega⟩) b.1) (ne_of_lt (b.2.1 ⟨0, by omega⟩))
    · exact absurd (Subsingleton.elim b.1 (c ⟨0, by omega⟩)) (ne_of_lt (b.2.2 ⟨0, by omega⟩))⟩
  exact isWeaklyExponentialSeq_of_isEmpty τ _

/-- When `1 ≤ D` and `W` is a subsingleton, every tuple function `φ : (Fin D ↪o W) → ℝ` is
`TupleEquiv`-equivalent to `0`. -/
theorem tupleEquiv_zero_of_subsingleton {W : Type*} [LinearOrder W] [Subsingleton W]
    {D : ℕ} (hD : 1 ≤ D) (φ : (Fin D ↪o W) → ℝ) : TupleEquiv φ 0 := by
  rcases eq_or_lt_of_le hD with rfl | hD2
  · rw [tupleEquiv_one_iff]
    by_cases hne : Nonempty W
    · rcases hne with ⟨w₀⟩
      refine ⟨-φ (singletonOrderEmb w₀), fun a ↦ ?_⟩
      have ha : a = singletonOrderEmb w₀ := by ext i; exact Subsingleton.elim _ _
      rw [ha]; simp
    · exact ⟨0, fun a ↦ (not_nonempty_iff.mp hne).elim (a 0)⟩
  · have hEq : φ = 0 := by
      ext a
      exact absurd (Subsingleton.elim (a ⟨0, by omega⟩) (a ⟨1, by omega⟩))
        (ne_of_lt (a.strictMono (by change 0 < 1; omega)))
    rw [hEq]; exact TupleEquiv.refl 0

end KMProperty

/-! ### Stage A single step: simultaneous diagonal regularization -/

section StageAStep

private def midTripleTupleEmb {W : Type*} [LinearOrder W] {D l : ℕ} (_hl : l < D)
    (a : Fin l ↪o W) {b₁ b₂ b₃ : W} (hb12 : b₁ < b₂) (hb23 : b₂ < b₃)
    (c : Fin (2 * (D - (l + 1))) ↪o W)
    (hab : ∀ u : Fin l, a u < b₁) (hbc : ∀ v : Fin (2 * (D - (l + 1))), b₃ < c v) :
    Fin (2 * D + 1 - l) ↪o W :=
  OrderEmbedding.ofStrictMono
    (fun idx ↦
      if hlt : idx.1 < l then a ⟨idx.1, hlt⟩
      else if _h1 : idx.1 = l then b₁
      else if _h2 : idx.1 = l + 1 then b₂
      else if _h3 : idx.1 = l + 2 then b₃
      else c ⟨idx.1 - (l + 3), by omega⟩)
    (fun i₁ i₂ hij ↦ by
      have hlt_val : i₁.1 < i₂.1 := hij
      have hb13 : b₁ < b₃ := hb12.trans hb23
      dsimp only
      split_ifs <;> first
        | exact a.strictMono (by change i₁.1 < i₂.1; omega)
        | exact c.strictMono (by change i₁.1 - (l + 3) < i₂.1 - (l + 3); omega)
        | exact ((hab _).trans hb13).trans (hbc _) | exact (hab _).trans hb13
        | exact (hab _).trans hb12 | exact hab _ | exact hb13.trans (hbc _)
        | exact hb23.trans (hbc _) | exact hbc _ | exact hb12 | exact hb23 | exact hb13 | omega)

private lemma succAbove_val_eq {n : ℕ} (p : Fin (n + 1)) (j : Fin n) :
    (p.succAbove j : ℕ) = if j.1 < p.1 then j.1 else j.1 + 1 := by
  by_cases h : j.1 < p.1
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h), Fin.val_castSucc]
    simp [h]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using not_lt.mp h), Fin.val_succ]
    simp [h]

private lemma midTriple_drop_two_eq {W : Type*} [LinearOrder W] {D l : ℕ} (hl : l < D)
    (a : Fin l ↪o W) {b₁ b₂ b₃ : W} (hb12 : b₁ < b₂) (hb23 : b₂ < b₃)
    (c : Fin (2 * (D - (l + 1))) ↪o W)
    (hab : ∀ u : Fin l, a u < b₁) (hbc : ∀ v : Fin (2 * (D - (l + 1))), b₃ < c v)
    (p : Fin ((2 * D - l) + 1)) (q : Fin ((2 * D - (l + 1)) + 1))
    (b : W) (hab' : ∀ u : Fin l, a u < b) (hbc' : ∀ v : Fin (2 * (D - (l + 1))), b < c v)
    (hcase : (p.1 = l + 2 ∧ q.1 = l ∧ b = b₂) ∨ (p.1 = l + 2 ∧ q.1 = l + 1 ∧ b = b₁) ∨
      (p.1 = l ∧ q.1 = l ∧ b = b₃) ∨ (p.1 = l ∧ q.1 = l + 1 ∧ b = b₂)) :
    subTuple (subTuple
      (subTuple (subTuple (midTripleTupleEmb hl a hb12 hb23 c hab hbc)
        (Fin.castOrderIso (by omega : (2 * D - l) + 1 = 2 * D + 1 - l)).toOrderEmbedding)
        (Fin.succAboveOrderEmb p))
      (Fin.castOrderIso (by omega : (2 * D - (l + 1)) + 1 = 2 * D - l)).toOrderEmbedding)
      (Fin.succAboveOrderEmb q) =
      midTupleEmb (by omega : l + 1 + 2 * (D - (l + 1)) = 2 * D - (l + 1)) a b c hab' hbc' := by
  ext idx
  simp only [subTuple_apply, OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply,
    Fin.succAboveOrderEmb_apply]
  set k₁ : ℕ := (q.succAbove idx : ℕ)
  have hk₁ : k₁ = if idx.1 < q.1 then idx.1 else idx.1 + 1 := succAbove_val_eq q idx
  set k₂ : ℕ := (p.succAbove (Fin.cast (by omega) (q.succAbove idx)) : ℕ)
  have hk₂ : k₂ = if k₁ < p.1 then k₁ else k₁ + 1 := by
    dsimp [k₂, k₁]; rw [succAbove_val_eq]; simp
  change (midTripleTupleEmb hl a hb12 hb23 c hab hbc ⟨k₂, by omega⟩ : W) = _
  dsimp only [midTripleTupleEmb, OrderEmbedding.ofStrictMono, RelEmbedding.ofMonotone]
  by_cases hlt : idx.1 < l
  · rw [midTupleEmb_apply_lt _ _ _ _ _ _ hlt]
    have hval : k₂ = idx.1 := by
      rcases hcase with h | h | h | h <;> (rw [hk₂, hk₁]; split_ifs <;> omega)
    simp [hval, hlt]
  · by_cases heq : idx.1 = l
    · rw [midTupleEmb_apply_eq _ _ _ _ _ _ heq]
      rcases hcase with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · have hv : k₂ = l + 1 := by rw [hk₂, hk₁]; split_ifs <;> omega
        simp [hv]
      · have hv : k₂ = l := by rw [hk₂, hk₁]; split_ifs <;> omega
        simp [hv]
      · have hv : k₂ = l + 2 := by rw [hk₂, hk₁]; split_ifs <;> omega
        simp [hv]
      · have hv : k₂ = l + 1 := by rw [hk₂, hk₁]; split_ifs <;> omega
        simp [hv]
    · have hgt : l < idx.1 := by omega
      rw [midTupleEmb_apply_gt _ _ _ _ _ _ hgt]
      have hval : k₂ = idx.1 + 2 := by
        rcases hcase with h | h | h | h <;> (rw [hk₂, hk₁]; split_ifs <;> omega)
      simp [hval, heq, show ¬ idx.1 + 2 < l by omega, show idx.1 + 2 ≠ l by omega,
        show idx.1 + 2 ≠ l + 1 by omega, show idx.1 + 2 - (l + 3) = idx.1 - (l + 1) by omega]

private lemma tripleHasType_slice_of_pairHasColor {W : Type*} [LinearOrder W] {D l : ℕ}
    (hl : l < D) {ψ : (Fin D ↪o W) → ℝ} {τ : SeqType}
    (hmono : ∀ F : Fin (2 * D + 1 - l) ↪o W,
      PairHasColor (.ofSeqType τ)
        (partialEval l hl.le ψ
          (subTuple (subTuple F (Fin.castOrderIso
            (by omega : (2 * D - l) + 1 = 2 * D + 1 - l)).toOrderEmbedding)
            (Fin.succAboveOrderEmb ⟨l + 2, by omega⟩)))
        (partialEval l hl.le ψ
          (subTuple (subTuple F (Fin.castOrderIso
            (by omega : (2 * D - l) + 1 = 2 * D + 1 - l)).toOrderEmbedding)
            (Fin.succAboveOrderEmb ⟨l, by omega⟩))))
    (a : Fin l ↪o W) (c : Fin (2 * (D - (l + 1))) ↪o W) :
    ∀ ⦃b₁ b₂ b₃ : {b : W // (∀ u, a u < b) ∧ (∀ v, b < c v)}⦄,
      b₁ < b₂ → b₂ < b₃ →
      TripleHasType (.ofSeqType τ)
        (partialEval (l + 1) hl ψ (midTupleEmb (by omega) a b₁.1 c b₁.2.1 b₁.2.2))
        (partialEval (l + 1) hl ψ (midTupleEmb (by omega) a b₂.1 c b₂.2.1 b₂.2.2))
        (partialEval (l + 1) hl ψ (midTupleEmb (by omega) a b₃.1 c b₃.2.1 b₃.2.2)) := by
  intro b₁ b₂ b₃ hb12 hb23
  have hp := hmono (midTripleTupleEmb hl a hb12 hb23 c b₁.2.1 b₃.2.2)
  rw [partialEval_step hl ψ, partialEval_step hl ψ,
    midTriple_drop_two_eq hl a hb12 hb23 c b₁.2.1 b₃.2.2 ⟨l + 2, by omega⟩ ⟨l, by omega⟩
      b₂.1 b₂.2.1 b₂.2.2 (Or.inl ⟨rfl, rfl, rfl⟩),
    midTriple_drop_two_eq hl a hb12 hb23 c b₁.2.1 b₃.2.2 ⟨l + 2, by omega⟩ ⟨l + 1, by omega⟩
      b₁.1 b₁.2.1 b₁.2.2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
    midTriple_drop_two_eq hl a hb12 hb23 c b₁.2.1 b₃.2.2 ⟨l, by omega⟩ ⟨l, by omega⟩
      b₃.1 b₃.2.1 b₃.2.2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))),
    midTriple_drop_two_eq hl a hb12 hb23 c b₁.2.1 b₃.2.2 ⟨l, by omega⟩ ⟨l + 1, by omega⟩
      b₂.1 b₂.2.1 b₂.2.2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))),
    pairHasColor_sub_iff] at hp
  exact hp

private def evenInteriorFin (M : ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun x : Fin M ↦ x.1 % 2 = 0 ∧ 2 ≤ x.1 ∧ x.1 + 1 < M

private lemma card_evenInteriorFin_bounds {M : ℕ} (hM : 4 ≤ M) :
    1 ≤ (evenInteriorFin M).card ∧ M ≤ 5 * (evenInteriorFin M).card := by
  let k := (M - 2) / 2
  let f : Fin k ↪ Fin M :=
    { toFun := fun m ↦ ⟨2 * m.1 + 2, by have := m.isLt; dsimp [k] at this; omega⟩
      inj' := fun m₁ m₂ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega) }
  have hsub : Finset.univ.map f ⊆ evenInteriorFin M := by
    intro x hx; rcases Finset.mem_map.mp hx with ⟨m, _, rfl⟩
    have hm := m.isLt; dsimp [k] at hm
    have hv : (f m).1 = 2 * m.1 + 2 := rfl
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hv]; omega, by rw [hv]; omega,
      by rw [hv]; omega⟩
  have hcard_ge : k ≤ (evenInteriorFin M).card := by simpa using Finset.card_le_card hsub
  exact ⟨(by dsimp [k]; omega : 1 ≤ k).trans hcard_ge, by dsimp [k] at hcard_ge; omega⟩

private lemma card_interval_adjPair_ne_two {D l M : ℕ}
    {a : Fin l ↪o evenInteriorFin M} {c : Fin (2 * (D - (l + 1))) ↪o evenInteriorFin M}
    (b₀ : {b : evenInteriorFin M // (∀ u, a u < b) ∧ (∀ v, b < c v)})
    {d : Fin (D - (l + 1)) ↪o Fin M}
    (hd_box : d ∈ boxTuples (c.trans (finsetSubtypeEmb (evenInteriorFin M)))) :
    let a' := a.trans (finsetSubtypeEmb (evenInteriorFin M))
    let hd := hasAdjPairs_of_mem_boxTuples hd_box
    Fintype.card {y : Fin M // (∀ u : Fin l, a' u < y) ∧
      (∀ v : Fin (2 * (D - (l + 1))), y < adjPairEmb d hd v)} ≠ 2 := by
  intro a' hd
  have hb₀_mem := (Finset.mem_filter.mp b₀.1.2).2
  have hlo : ∀ u : Fin l, (a' u).1 < b₀.1.1.1 - 1 := fun u ↦ by
    have hau := (Finset.mem_filter.mp (a u).2).2.1
    have hlt : (a u).1.1 < b₀.1.1.1 := b₀.2.1 u
    have ha'_eq : a' u = (a u).1 := by simp [a']
    rw [ha'_eq]; omega
  have hhi : ∀ v : Fin (2 * (D - (l + 1))), b₀.1.1.1 + 1 < (adjPairEmb d hd v).1 := fun v ↦ by
    have hq_pos : 0 < D - (l + 1) := by have := v.isLt; omega
    have hc0_mem := (Finset.mem_filter.mp (c ⟨0, by omega⟩).2).2.1
    have hc0_gt : b₀.1.1.1 < (c ⟨0, by omega⟩).1.1 := b₀.2.2 ⟨0, by omega⟩
    have hd0_ge : (c ⟨0, by omega⟩).1.1 ≤ (d ⟨0, hq_pos⟩).1 := by
      simpa using (mem_boxTuples_iff.mp hd_box ⟨0, hq_pos⟩).1
    have hadj0 : (d ⟨0, hq_pos⟩).1 ≤ (adjPairEmb d hd v).1 := by
      have hm : adjPairEmb d hd ⟨0, by omega⟩ ≤ adjPairEmb d hd v :=
        (adjPairEmb d hd).monotone (show (⟨0, by omega⟩ : Fin _) ≤ v from Nat.zero_le v.1)
      change (adjPairEmb d hd ⟨0, by omega⟩).1 ≤ (adjPairEmb d hd v).1 at hm
      rw [adjPairEmb_apply] at hm; simpa using hm
    omega
  let emb3 : Fin 3 → {y : Fin M // (∀ u, a' u < y) ∧ (∀ v, y < adjPairEmb d hd v)} :=
    fun m ↦ ⟨⟨b₀.1.1.1 - 1 + m.1, by have := m.isLt; omega⟩,
      fun u ↦ by change (a' u).1 < b₀.1.1.1 - 1 + m.1; have := hlo u; omega,
      fun v ↦ by
        change b₀.1.1.1 - 1 + m.1 < (adjPairEmb d hd v).1
        have := hhi v; have := m.isLt; omega⟩
  have hcard3 : 3 ≤ Fintype.card {y : Fin M // (∀ u, a' u < y) ∧ (∀ v, y < adjPairEmb d hd v)} := by
    simpa using Fintype.card_le_of_injective emb3 fun m₁ m₂ h ↦
      Fin.ext (by have hv := congrArg (fun z ↦ z.1.1) h; dsimp [emb3] at hv; omega)
  omega

private lemma exists_regularized_on_evenInteriorFin {D l M : ℕ} (hl : l < D) {τ : SeqType}
    (ψ : (Fin D ↪o Fin M) → ℝ)
    (hmono : ∀ F : Fin (2 * D + 1 - l) ↪o Fin M,
      PairHasColor (.ofSeqType τ)
        (partialEval l hl.le ψ
          (subTuple (subTuple F (Fin.castOrderIso
            (by omega : (2 * D - l) + 1 = 2 * D + 1 - l)).toOrderEmbedding)
            (Fin.succAboveOrderEmb ⟨l + 2, by omega⟩)))
        (partialEval l hl.le ψ
          (subTuple (subTuple F (Fin.castOrderIso
            (by omega : (2 * D - l) + 1 = 2 * D + 1 - l)).toOrderEmbedding)
            (Fin.succAboveOrderEmb ⟨l, by omega⟩)))) :
    ∃ θ : (Fin D ↪o Fin M) → ℝ,
      IndepOfCoord θ ⟨l, hl⟩ ∧
      HasKMProperty (l + 1) (l + 1) (by omega) le_rfl hl τ.fromTriple
        (restrictTupleFun (ψ - θ) (evenInteriorFin M)) := by
  classical
  set q := D - (l + 1)
  let B_int (a' : Fin l ↪o Fin M) (e : Fin (2 * q) ↪o Fin M) :=
    {y : Fin M // (∀ u : Fin l, a' u < y) ∧ (∀ v : Fin (2 * q), y < e v)}
  have hshift : ∀ (a' : Fin l ↪o Fin M) (e : Fin (2 * q) ↪o Fin M),
      Fintype.card (B_int a' e) ≠ 2 →
      ∃ t : ℝ, IsWeaklyExponentialSeq τ.fromTriple
        (fun y : B_int a' e ↦
          partialEval (l + 1) hl ψ (midTupleEmb (by omega) a' y.1 e y.2.1 y.2.2) - t) :=
    fun a' e hcard ↦ isShiftedExponentialSeq_iff.mp
      (isShiftedExponentialSeq_of_forall_tripleHasType hcard
        (tripleHasType_slice_of_pairHasColor hl hmono a' e))
  let ρ (a' : Fin l ↪o Fin M) (d : Fin q ↪o Fin M) : ℝ :=
    if hd : HasAdjPairs d then
      if hcard : Fintype.card (B_int a' (adjPairEmb d hd)) ≠ 2 then
        (hshift a' (adjPairEmb d hd) hcard).choose
      else 0
    else 0
  let ξ (a' : Fin l ↪o Fin M) : (Fin q ↪o Fin M) → ℝ :=
    (exists_hypercubicEval_eq_boxTupleSum (ρ a')).choose
  have hξ : ∀ (a' : Fin l ↪o Fin M) (c' : Fin (2 * q) ↪o Fin M),
      hypercubicEval (ξ a') c' = boxTupleSum (ρ a') c' :=
    fun a' ↦ (exists_hypercubicEval_eq_boxTupleSum (ρ a')).choose_spec
  let preEmb : Fin l ↪o Fin D :=
    OrderEmbedding.ofStrictMono (fun u ↦ ⟨u.1, by omega⟩) (fun _ _ h ↦ h)
  let sufEmb : Fin q ↪o Fin D :=
    OrderEmbedding.ofStrictMono (fun v ↦ ⟨l + 1 + v.1, by omega⟩)
      (fun _ _ h ↦ by change l + 1 + _ < l + 1 + _; have : _ < _ := h; omega)
  let θ : (Fin D ↪o Fin M) → ℝ := fun x ↦ ξ (subTuple x preEmb) (subTuple x sufEmb)
  have hθ_indep : IndepOfCoord θ ⟨l, hl⟩ := by
    rw [indepOfCoord_iff]
    intro x x' hxx'
    have hpre : subTuple x preEmb = subTuple x' preEmb := by
      ext u; rw [subTuple_apply, subTuple_apply]
      exact congrArg Fin.val (hxx' (preEmb u) (Fin.ne_of_val_ne (by change u.1 ≠ l; omega)))
    have hsuf : subTuple x sufEmb = subTuple x' sufEmb := by
      ext v; rw [subTuple_apply, subTuple_apply]
      exact congrArg Fin.val (hxx' (sufEmb v) (Fin.ne_of_val_ne (by change l + 1 + v.1 ≠ l; omega)))
    dsimp only [θ]; rw [hpre, hsuf]
  let S_ev := evenInteriorFin M
  refine ⟨θ, hθ_indep, hasKMProperty_iff.mpr fun a c ↦ ?_⟩
  let a' : Fin l ↪o Fin M := a.trans (finsetSubtypeEmb S_ev)
  have hc_cast : 2 * D - (l + 1) - (l + 1) = 2 * q := by omega
  let c₀ : Fin (2 * q) ↪o S_ev := subTuple c (Fin.castOrderIso hc_cast.symm).toOrderEmbedding
  let c' : Fin (2 * q) ↪o Fin M := c₀.trans (finsetSubtypeEmb S_ev)
  let Dom := {b : S_ev // (∀ u : Fin (l + 1 - 1), a u < b) ∧
    (∀ v : Fin (2 * D - (l + 1) - (l + 1)), b < c v)}
  have ha'_lt : ∀ (b : Dom) (u : Fin l), a' u < b.1.1 := fun b u ↦ by simpa [a'] using b.2.1 u
  have hc'_gt : ∀ (b : Dom) (v : Fin (2 * q)), b.1.1 < c' v := fun b v ↦ by
    simpa [c', c₀, subTuple_apply] using b.2.2 (Fin.cast hc_cast.symm v)
  have hadj_gt : ∀ (b : Dom) (d : boxTuples c') (v : Fin (2 * q)),
      b.1.1 < adjPairEmb d.1 (hasAdjPairs_of_mem_boxTuples d.2) v := fun b d v ↦ by
    have hq_pos : 0 < q := by have := v.isLt; omega
    have hb_c0 : b.1.1 < c' ⟨0, by omega⟩ := hc'_gt b ⟨0, by omega⟩
    have hc0_d0 : c' ⟨0, by omega⟩ ≤ d.1 ⟨0, hq_pos⟩ := (mem_boxTuples_iff.mp d.2 ⟨0, hq_pos⟩).1
    have hd0_v : (d.1 ⟨0, hq_pos⟩).1 ≤
        (adjPairEmb d.1 (hasAdjPairs_of_mem_boxTuples d.2) v).1 := by
      have hm : adjPairEmb d.1 (hasAdjPairs_of_mem_boxTuples d.2) ⟨0, by omega⟩ ≤
          adjPairEmb d.1 (hasAdjPairs_of_mem_boxTuples d.2) v :=
        (adjPairEmb d.1 (hasAdjPairs_of_mem_boxTuples d.2)).monotone
          (show (⟨0, by omega⟩ : Fin _) ≤ v from Nat.zero_le v.1)
      change (adjPairEmb d.1 (hasAdjPairs_of_mem_boxTuples d.2) ⟨0, by omega⟩).1 ≤
        (adjPairEmb d.1 (hasAdjPairs_of_mem_boxTuples d.2) v).1 at hm
      rw [adjPairEmb_apply] at hm; simpa using hm
    exact hb_c0.trans_le (hc0_d0.trans hd0_v)
  by_cases hne : Nonempty Dom
  · obtain ⟨b₀⟩ := hne
    let b₀' : {b : S_ev // (∀ u : Fin l, a u < b) ∧ (∀ v : Fin (2 * q), b < c₀ v)} :=
      ⟨b₀.1, b₀.2.1, fun v ↦ by dsimp [c₀]; rw [subTuple_apply]; exact b₀.2.2 _⟩
    have hpointwise : ∀ b : Dom,
        partialEval (l + 1) hl (restrictTupleFun (ψ - θ) S_ev)
          (midTupleEmb (by omega) a b.1 c b.2.1 b.2.2) =
        ∑ d ∈ (boxTuples c').attach,
          (partialEval (l + 1) hl ψ
            (midTupleEmb (by omega : l + 1 + 2 * q = 2 * D - (l + 1)) a' b.1.1
              (adjPairEmb d.1 (hasAdjPairs_of_mem_boxTuples d.2)) (ha'_lt b) (hadj_gt b d)) -
            ρ a' d.1) := by
      intro b
      have hmid_eq : (midTupleEmb (by omega) a b.1 c b.2.1 b.2.2).trans (finsetSubtypeEmb S_ev) =
          midTupleEmb (by omega : l + 1 + 2 * q = 2 * D - (l + 1)) a' b.1.1 c'
            (ha'_lt b) (hc'_gt b) := by
        refine RelEmbedding.ext fun idx ↦ ?_; rw [RelEmbedding.trans_apply]
        by_cases hlt : idx.1 < l
        · rw [midTupleEmb_apply_lt _ _ _ _ _ _ hlt, midTupleEmb_apply_lt _ _ _ _ _ _ hlt]; rfl
        · by_cases heq : idx.1 = l
          · rw [midTupleEmb_apply_eq _ _ _ _ _ _ heq, midTupleEmb_apply_eq _ _ _ _ _ _ heq,
              finsetSubtypeEmb_apply]
          · have hgt : l < idx.1 := by omega
            rw [midTupleEmb_apply_gt _ _ _ _ _ _ hgt, midTupleEmb_apply_gt _ _ _ _ _ _ hgt]
            simp [c', c₀, subTuple_apply]
      rw [partialEval_restrictTupleFun hl (ψ - θ) S_ev, hmid_eq, partialEval_sub]
      let g_b : (Fin q ↪o Fin M) → ℝ := fun d ↦
        if hbd : ∀ j : Fin q, b.1.1 < d j then
          ψ (midTupleEmb (by omega : l + 1 + q = D) a' b.1.1 d (ha'_lt b) hbd)
        else 0
      have hψ_eval : ∀ (e : Fin (2 * q) ↪o Fin M) (hbe : ∀ v : Fin (2 * q), b.1.1 < e v),
          partialEval (l + 1) hl ψ
            (midTupleEmb (by omega : l + 1 + 2 * q = 2 * D - (l + 1)) a' b.1.1 e
              (ha'_lt b) hbe) = hypercubicEval g_b e := fun e hbe ↦ by
        rw [partialEval_midTupleEmb_eq_sum hl ψ a' b.1.1 e (ha'_lt b) hbe, hypercubicEval_def]
        refine Finset.sum_congr rfl fun ε _ ↦ ?_
        have hbd : ∀ j : Fin q, b.1.1 < subTuple e (cubeCornerEmb ε) j :=
          fun j ↦ by rw [subTuple_apply]; exact hbe _
        dsimp only [g_b]; split_ifs with h'
        · rfl
        · exact absurd hbd h'
      have hθ_eval : partialEval (l + 1) hl θ
          (midTupleEmb (by omega : l + 1 + 2 * q = 2 * D - (l + 1)) a' b.1.1 c'
            (ha'_lt b) (hc'_gt b)) = boxTupleSum (ρ a') c' := by
        rw [partialEval_midTupleEmb_eq_sum hl θ a' b.1.1 c' (ha'_lt b) (hc'_gt b),
          ← hξ a' c', hypercubicEval_def]
        refine Finset.sum_congr rfl fun ε _ ↦ ?_
        congr 1; dsimp only [θ]
        have hbc_ε : ∀ j : Fin q, b.1.1 < subTuple c' (cubeCornerEmb ε) j :=
          fun j ↦ by rw [subTuple_apply]; exact hc'_gt b _
        have hp_eq : subTuple (midTupleEmb (by omega : l + 1 + q = D) a' b.1.1
            (subTuple c' (cubeCornerEmb ε)) (ha'_lt b) hbc_ε) preEmb = a' := by
          ext u; rw [subTuple_apply, midTupleEmb_apply_lt _ _ _ _ _ _ (by change u.1 < l; omega)]
          rfl
        have hs_eq : subTuple (midTupleEmb (by omega : l + 1 + q = D) a' b.1.1
            (subTuple c' (cubeCornerEmb ε)) (ha'_lt b) hbc_ε) sufEmb =
            subTuple c' (cubeCornerEmb ε) := by
          ext v; rw [subTuple_apply,
            midTupleEmb_apply_gt _ _ _ _ _ _ (by change l < l + 1 + v.1; omega)]
          have hsuf_v : (sufEmb v).1 = l + 1 + v.1 := rfl
          have hv : (⟨(sufEmb v).1 - (l + 1), by omega⟩ : Fin q) = v := by ext; simp [hsuf_v]
          exact congrArg (fun j ↦ (subTuple c' (cubeCornerEmb ε) j : ℕ)) hv
        rw [hp_eq, hs_eq]
      rw [hψ_eval c' (hc'_gt b), hθ_eval, hypercubicEval_fin_eq_sum_adjPairs_attach g_b c',
        boxTupleSum_def, ← Finset.sum_attach (boxTuples c'), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← hψ_eval (adjPairEmb d.1 (hasAdjPairs_of_mem_boxTuples d.2)) (hadj_gt b d)]
    rw [show (fun b : Dom ↦ partialEval (l + 1) hl (restrictTupleFun (ψ - θ) S_ev)
        (midTupleEmb (by omega) a b.1 c b.2.1 b.2.2)) = _ from funext hpointwise]
    refine isWeaklyExponentialSeq_finset_sum τ.fromTriple (boxTuples c').attach fun d _ ↦ ?_
    have hd_adj : HasAdjPairs d.1 := hasAdjPairs_of_mem_boxTuples d.2
    have hne2 : Fintype.card (B_int a' (adjPairEmb d.1 hd_adj)) ≠ 2 :=
      card_interval_adjPair_ne_two b₀' d.2
    have hρ_eq : ρ a' d.1 = (hshift a' (adjPairEmb d.1 hd_adj) hne2).choose := by
      dsimp only [ρ]; simp only [hd_adj, hne2, ne_eq, not_false_eq_true, ↓reduceDIte]
    rw [hρ_eq]
    exact (hshift a' (adjPairEmb d.1 hd_adj) hne2).choose_spec.comp_orderEmbedding
      (OrderEmbedding.ofStrictMono (fun b ↦ ⟨b.1.1, ha'_lt b, hadj_gt b d⟩) (fun _ _ hlt ↦ hlt))
  · have hempty : IsEmpty Dom := not_nonempty_iff.mp hne
    exact isWeaklyExponentialSeq_of_isEmpty τ.fromTriple _

private def dropAt {V : Type*} [LinearOrder V] {D l : ℕ} (hl : l < D)
    (p : Fin ((2 * D - l) + 1)) (F : Fin (2 * D + 1 - l) ↪o V) : Fin (2 * D - l) ↪o V :=
  subTuple (subTuple F (Fin.castOrderIso (by omega)).toOrderEmbedding) (Fin.succAboveOrderEmb p)

private lemma pairHasColor_dropAt {W V : Type*} [LinearOrder W] [LinearOrder V]
    {D l s : ℕ} (hl : l < D) (φ_l : Fin s → (Fin D ↪o W) → ℝ)
    {T : Finset W} {χ : Fin s → TripleColor}
    (hT_mono : IsOrderedMono (fun (F : Fin (2 * D + 1 - l) ↪o W) (i : Fin s) ↦
      pairColor (partialEval l hl.le (φ_l i) (dropAt hl ⟨l + 2, by omega⟩ F))
        (partialEval l hl.le (φ_l i) (dropAt hl ⟨l, by omega⟩ F))) T χ)
    (ι : V ↪o T) (i : Fin s) (c : TripleColor) (hc : χ i = c)
    (F : Fin (2 * D + 1 - l) ↪o V) :
    PairHasColor c
      (partialEval l hl.le (fun x ↦ φ_l i (x.trans (ι.trans (finsetSubtypeEmb T))))
        (dropAt hl ⟨l + 2, by omega⟩ F))
      (partialEval l hl.le (fun x ↦ φ_l i (x.trans (ι.trans (finsetSubtypeEmb T))))
        (dropAt hl ⟨l, by omega⟩ F)) := by
  have hm_at := congrFun (isOrderedMono_iff.mp hT_mono (F.trans ι)) i
  let F_W : Fin (2 * D + 1 - l) ↪o W := (F.trans ι).trans (finsetSubtypeEmb T)
  have hpair := pairHasColor_pairColor
    (partialEval l hl.le (φ_l i) (dropAt hl ⟨l + 2, by omega⟩ F_W))
    (partialEval l hl.le (φ_l i) (dropAt hl ⟨l, by omega⟩ F_W))
  rw [hm_at, hc] at hpair
  rw [partialEval_comp_orderEmbedding hl.le (φ_l i) (ι.trans (finsetSubtypeEmb T)),
    partialEval_comp_orderEmbedding hl.le (φ_l i) (ι.trans (finsetSubtypeEmb T))]
  convert hpair using 2 <;> (ext j; simp [dropAt, F_W, subTuple_apply])

/-- Single inductive step of simultaneous diagonal partial-evaluation regularization: for `1 ≤ D`,
`l < D`, and `s : ℕ`, there exists `C ≥ 1` such that for every finite linear order `W` and family
`φ_l : Fin s → (Fin D ↪o W) → ℝ` satisfying `HasKMProperty k k` for all `1 ≤ k ≤ l`, there exist
`S_next : Finset W` and `φ_next : Fin s → (Fin D ↪o S_next) → ℝ` with
`Fintype.card W ≤ towerNat (2 * D + 1 - l) (C * S_next.card)` (`1 ≤ S_next.card` if `W` is
nonempty), `TupleEquiv (restrictTupleFun (φ_l i) S_next) (φ_next i)`, and `HasKMProperty k k` for
all `1 ≤ k ≤ l + 1`. -/
theorem exists_stageA_step {D l : ℕ} (hD : 1 ≤ D) (hl : l < D) (s : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (W : Type*) [Fintype W] [LinearOrder W] (φ_l : Fin s → (Fin D ↪o W) → ℝ),
        (∀ (i : Fin s) (k : ℕ) (hk1 : 1 ≤ k) (hkl : k ≤ l),
          ∃ τ : SeqType, HasKMProperty k k hk1 le_rfl (hkl.trans hl.le) τ (φ_l i)) →
        ∃ (S_next : Finset W) (φ_next : Fin s → (Fin D ↪o S_next) → ℝ),
          Fintype.card W ≤ towerNat (2 * D + 1 - l) (C * S_next.card) ∧
          (1 ≤ Fintype.card W → 1 ≤ S_next.card) ∧
          (∀ i : Fin s, TupleEquiv (restrictTupleFun (φ_l i) S_next) (φ_next i)) ∧
          ∀ (i : Fin s) (k : ℕ) (hk1 : 1 ≤ k) (hkl1 : k ≤ l + 1),
            ∃ τ : SeqType, HasKMProperty k k hk1 le_rfl (hkl1.trans hl) τ (φ_next i) := by
  classical
  obtain ⟨C_R, hC_R, hRamsey⟩ := exists_orderedRamsey_finite_le_towerNat
    (Fin s → TripleColor) (by omega : 1 ≤ 2 * D + 1 - l)
  let B : ℕ := 2 * D + 3
  refine ⟨C_R * B, Nat.mul_pos hC_R (by dsimp [B]; omega), fun W _ _ φ_l hprev ↦ ?_⟩
  let col : (Fin (2 * D + 1 - l) ↪o W) → Fin s → TripleColor := fun F i ↦
    pairColor (partialEval l hl.le (φ_l i) (dropAt hl ⟨l + 2, by omega⟩ F))
      (partialEval l hl.le (φ_l i) (dropAt hl ⟨l, by omega⟩ F))
  obtain ⟨T, χ, hT_mono, hW_le, hT_pos⟩ := hRamsey W col
  set M := T.card
  by_cases hbad : (∃ i : Fin s, χ i = .T0) ∨ M ≤ 3
  · have hM_le_B : M ≤ B := by
      rcases hbad with ⟨i, hi0⟩ | hM3
      · have hT0 : ∀ F : Fin (2 * D + 1 - l) ↪o T, PairHasColor .T0
            (partialEval l hl.le (restrictTupleFun (φ_l i) T) (dropAt hl ⟨l + 2, by omega⟩ F))
            (partialEval l hl.le (restrictTupleFun (φ_l i) T) (dropAt hl ⟨l, by omega⟩ F)) := by
          intro F; rw [restrictTupleFun_def]
          exact pairHasColor_dropAt hl φ_l hT_mono (RelEmbedding.refl _) i .T0 hi0 F
        have hcardT := card_le_of_forall_partialEval_pairHasColor_T0 hl hT0
        rw [Fintype.card_coe] at hcardT; dsimp [M, B] at hcardT ⊢; omega
      · dsimp [B]; omega
    let S_next : Finset W := if hne : T.Nonempty then {hne.choose} else ∅
    have hSub : Subsingleton S_next := Fintype.card_le_one_iff_subsingleton.mp (by
      rw [Fintype.card_coe]; dsimp [S_next]; split_ifs <;> simp)
    have hM_le_S : M ≤ B * S_next.card := by
      by_cases hne : T.Nonempty
      · have hSc : S_next.card = 1 := by dsimp [S_next]; simp [hne]
        rw [hSc, mul_one]; exact hM_le_B
      · have hM0 : M = 0 := by simp [M, Finset.not_nonempty_iff_eq_empty.mp hne]
        rw [hM0]; exact Nat.zero_le _
    refine ⟨S_next, fun _ ↦ 0, hW_le.trans (towerNat_mono_right (by
      calc C_R * M ≤ C_R * (B * S_next.card) := Nat.mul_le_mul_left C_R hM_le_S
        _ = C_R * B * S_next.card := (mul_assoc _ _ _).symm)),
      fun hW1 ↦ by
        have hne : T.Nonempty := Finset.card_pos.mp (by have := hT_pos hW1; omega)
        dsimp [S_next]; simp [hne],
      fun i ↦ tupleEquiv_zero_of_subsingleton hD _,
      fun _ k hk1 hkl1 ↦ ⟨.T1, hasKMProperty_zeroFun hk1 le_rfl (hkl1.trans hl) .T1⟩⟩
  · push Not at hbad
    rcases hbad with ⟨hno_T0, hM_gt3⟩
    have hM4 : 4 ≤ M := by omega
    have hτ_ex : ∀ i : Fin s, ∃ τ : SeqType, χ i = .ofSeqType τ := fun i ↦ by
      rcases h : χ i with _ | τ
      · exact absurd h (hno_T0 i)
      · exact ⟨τ, rfl⟩
    let τ₀ : Fin s → SeqType := fun i ↦ (hτ_ex i).choose
    let eT : Fin M ≃o T := T.orderIsoOfFin rfl
    let embM : Fin M ↪o W := eT.toOrderEmbedding.trans (finsetSubtypeEmb T)
    let ψ : Fin s → (Fin D ↪o Fin M) → ℝ := fun i x ↦ φ_l i (x.trans embM)
    have hreg : ∀ i : Fin s, ∃ θ : (Fin D ↪o Fin M) → ℝ,
        IndepOfCoord θ ⟨l, hl⟩ ∧
        HasKMProperty (l + 1) (l + 1) (by omega) le_rfl hl (τ₀ i).fromTriple
          (restrictTupleFun (ψ i - θ) (evenInteriorFin M)) :=
      fun i ↦ exists_regularized_on_evenInteriorFin hl (ψ i)
        (pairHasColor_dropAt hl φ_l hT_mono eT.toOrderEmbedding i (.ofSeqType (τ₀ i))
          (hτ_ex i).choose_spec)
    let θ : Fin s → (Fin D ↪o Fin M) → ℝ := fun i ↦ (hreg i).choose
    let S_ev := evenInteriorFin M
    let S_next : Finset W := S_ev.map embM.toEmbedding
    have hScard : S_next.card = S_ev.card := Finset.card_map _
    obtain ⟨hSev_pos, hM_le5⟩ := card_evenInteriorFin_bounds hM4
    let toNext : S_ev → S_next := fun x ↦ ⟨embM x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
    have hbij : Function.Bijective toNext :=
      ⟨fun _ _ h ↦ Subtype.ext (embM.injective (congrArg Subtype.val h)),
       fun y ↦ let ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.2; ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
    let isoEv : S_ev ≃o S_next :=
      { toEquiv := Equiv.ofBijective toNext hbij, map_rel_iff' := embM.le_iff_le }
    let isoS : S_next ≃o S_ev := isoEv.symm
    let φ_next : Fin s → (Fin D ↪o S_next) → ℝ := fun i x ↦
      restrictTupleFun (ψ i - θ i) S_ev (x.trans isoS.toOrderEmbedding)
    have hemb_comm : (isoS.toOrderEmbedding.trans (finsetSubtypeEmb S_ev)).trans embM =
        finsetSubtypeEmb S_next := by
      ext x; simp only [RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding,
        finsetSubtypeEmb_apply]
      change (isoEv.toEquiv (isoEv.toEquiv.symm x)).1 = x.1; rw [Equiv.apply_symm_apply]
    refine ⟨S_next, φ_next, hW_le.trans (towerNat_mono_right (by
      have h5B : 5 ≤ B := by dsimp [B]; omega
      calc C_R * M ≤ C_R * (5 * S_ev.card) := Nat.mul_le_mul_left C_R hM_le5
        _ ≤ C_R * (B * S_next.card) := by
            rw [hScard]; exact Nat.mul_le_mul_left C_R (Nat.mul_le_mul_right _ h5B)
        _ = C_R * B * S_next.card := (mul_assoc _ _ _).symm)),
      fun _ ↦ hScard ▸ hSev_pos, fun i ↦ by
        have hteq_M : TupleEquiv (ψ i) (ψ i - θ i) :=
          (tupleEquiv_sub_of_indepOfCoord (ψ i) (hreg i).choose_spec.1).symm
        have hteq_ev := (hteq_M.restrictTupleFun S_ev).comp_orderEmbedding isoS.toOrderEmbedding
        convert hteq_ev using 1
        ext x; rw [restrictTupleFun_apply, restrictTupleFun_apply]; dsimp only [ψ]
        congr 1; ext j; simpa [embM] using DFunLike.congr_fun hemb_comm.symm (x j),
      fun i k hk1 hkl1 ↦ by
        rcases eq_or_lt_of_le hkl1 with rfl | hlt_l1
        · exact ⟨(τ₀ i).fromTriple,
            (hreg i).choose_spec.2.comp_orderEmbedding isoS.toOrderEmbedding⟩
        · obtain ⟨τ_k, hτ_k⟩ := hprev i k hk1 (Nat.lt_succ_iff.mp hlt_l1)
          have hM_km : HasKMProperty k k hk1 le_rfl (by omega) τ_k (ψ i - θ i) :=
            (hτ_k.comp_orderEmbedding embM).sub_of_indepOfCoord (hreg i).choose_spec.1
              (by change k ≤ l; omega)
          exact ⟨τ_k, (hM_km.restrictTupleFun S_ev).comp_orderEmbedding isoS.toOrderEmbedding⟩⟩

end StageAStep

end Papers.arxiv_2602_18316
