module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weibo Fu, Qian Qin, Guanyang Wang,
   "Spectral Gap for the Binary Fixed-Margin Swap Chain", arXiv:2606.22636,
   https://arxiv.org/abs/2606.22636. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22636.Defs
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.DisjointDecomposition
public import PaperLib.Probability.MarkovChain.RelaxationTime
public import PaperLib.Probability.MarkovChain.GibbsAveraging
public import Mathlib.Data.Finset.Sort

import Papers.arxiv_2606_22636.Connectivity

/-!
# Reduction to Three Rows for the Binary Fixed-Margin Heat-Bath Chain

This module formalizes Section 4 (Lemma 4.1) and the `m = 2` base case in Section 6 of
Fu–Qin–Wang (`arXiv:2606.22636`). It introduces the complementary projections `R_θ = I - E_θ`
and heat-bath Laplacian `Q_H = ∑_θ R_θ`, proves commutation `E_θ E_{θ'} = E_{θ'} E_θ` for
disjoint row pairs, establishes the three-row conditional reduction showing
`γ_H ≥ (m.choose 2)⁻¹` whenever every conditioned three-row heat-bath chain has spectral gap at
least `1 / 3`, and proves that the two-row heat-bath chain has spectral gap `1`. All results are
proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_22636

open Finset Matrix ProbabilityTheory

/-! ## Private `l2Inner` Helpers -/

private theorem l2Inner_sub_left {S : Type*} [Fintype S] (π f₁ f₂ g : S → ℝ) :
    l2Inner π (f₁ - f₂) g = l2Inner π f₁ g - l2Inner π f₂ g := by
  simp only [l2Inner_def, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

private theorem l2Inner_sub_right {S : Type*} [Fintype S] (π f g₁ g₂ : S → ℝ) :
    l2Inner π f (g₁ - g₂) = l2Inner π f g₁ - l2Inner π f g₂ := by
  rw [l2Inner_comm, l2Inner_sub_left, l2Inner_comm, l2Inner_comm π g₂ f]

private theorem l2Inner_sum_left {S ι : Type*} [Fintype S] (π : S → ℝ) (s : Finset ι)
    (f : ι → S → ℝ) (g : S → ℝ) :
    l2Inner π (∑ i ∈ s, f i) g = ∑ i ∈ s, l2Inner π (f i) g := by
  simp only [l2Inner_def, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem l2Inner_sum_right {S ι : Type*} [Fintype S] (π : S → ℝ) (s : Finset ι)
    (f : S → ℝ) (g : ι → S → ℝ) :
    l2Inner π f (∑ i ∈ s, g i) = ∑ i ∈ s, l2Inner π f (g i) := by
  rw [l2Inner_comm, l2Inner_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ l2Inner_comm π (g i) f

private theorem l2Inner_smul_right {S : Type*} [Fintype S] (π : S → ℝ) (c : ℝ) (f g : S → ℝ) :
    l2Inner π f (c • g) = c * l2Inner π f g := by
  rw [l2Inner_comm, l2Inner_smul_left, l2Inner_comm]

private theorem l2Inner_sq_le_mul {S : Type*} [Fintype S] {π : S → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (u v : S → ℝ) :
    l2Inner π u v ^ 2 ≤ l2Inner π u u * l2Inner π v v := by
  by_cases hu : l2Inner π u u = 0
  · have hsum : ∑ x : S, π x * (u x * u x) = 0 := by rwa [← l2Inner_def]
    have hzero : ∀ x : S, π x * (u x * u x) = 0 := fun x ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
        mul_nonneg (hπ y) (mul_self_nonneg _)).mp hsum x (Finset.mem_univ x)
    have huv : l2Inner π u v = 0 := by
      rw [l2Inner_def]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rcases mul_eq_zero.mp (hzero x) with hpx | hux
      · simp [hpx]
      · have hux0 : u x = 0 := mul_self_eq_zero.mp hux
        simp [hux0]
    simp [hu, huv]
  · have hpos : 0 < l2Inner π u u :=
      lt_of_le_of_ne (l2Inner_self_nonneg hπ u) (Ne.symm hu)
    set t : ℝ := -(l2Inner π u v / l2Inner π u u)
    have hnn : 0 ≤ l2Inner π (t • u + v) (t • u + v) := l2Inner_self_nonneg hπ _
    have hexp :
        l2Inner π (t • u + v) (t • u + v) =
          t ^ 2 * l2Inner π u u + 2 * t * l2Inner π u v + l2Inner π v v := by
      rw [l2Inner_add_left, l2Inner_comm (g := t • u + v), l2Inner_add_left,
        l2Inner_comm (g := t • u + v), l2Inner_add_left]
      simp only [l2Inner_smul_left, l2Inner_smul_right, l2Inner_comm π v u]
      ring
    rw [hexp] at hnn
    have hmul : 0 ≤ l2Inner π u u *
        (t ^ 2 * l2Inner π u u + 2 * t * l2Inner π u v + l2Inner π v v) :=
      mul_nonneg hpos.le hnn
    have hsimp :
        l2Inner π u u * (t ^ 2 * l2Inner π u u + 2 * t * l2Inner π u v + l2Inner π v v) =
          l2Inner π u u * l2Inner π v v - l2Inner π u v ^ 2 := by
      simp only [t]
      field_simp [hu]
      ring
    linarith

/-! ## Part 1: Complementary Projections and Heat-Bath Laplacian -/

/-- The complementary projection `R_θ = I - E_θ` associated to a row pair `θ`. -/
noncomputable def rowPairProjComp {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) (θ : IndexPair m) :
    Matrix (FixedMarginSpace r c) (FixedMarginSpace r c) ℝ :=
  1 - rowPairProj r c θ

/-- Definitional equation for `rowPairProjComp`. -/
theorem rowPairProjComp_def {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) (θ : IndexPair m) :
    rowPairProjComp r c θ = 1 - rowPairProj r c θ := by rfl

/-- The heat-bath Laplacian `Q_H = ∑_θ R_θ = ∑_θ (I - E_θ)`. -/
noncomputable def heatBathLaplacian {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    Matrix (FixedMarginSpace r c) (FixedMarginSpace r c) ℝ :=
  ∑ θ : IndexPair m, rowPairProjComp r c θ

/-- Definitional equation for `heatBathLaplacian`. -/
theorem heatBathLaplacian_def {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    heatBathLaplacian r c = ∑ θ : IndexPair m, rowPairProjComp r c θ := by rfl

/-- The heat-bath transition matrix satisfies `P_H = I - (m.choose 2)⁻¹ • Q_H` for `2 ≤ m`. -/
theorem heatBathMatrix_eq_one_sub_laplacian {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hm : 2 ≤ m) :
    heatBathMatrix r c = 1 - ((m.choose 2 : ℝ)⁻¹) • heatBathLaplacian r c := by
  have hmpos : (m.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
  rw [heatBathLaplacian_def]
  simp only [rowPairProjComp_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    card_indexPair, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hmpos,
    one_smul, sub_sub_cancel, heatBathMatrix_def]

/-- Equivalently, `Q_H = (m.choose 2) • (I - P_H)` for `2 ≤ m`. -/
theorem heatBathLaplacian_eq_smul_one_sub {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hm : 2 ≤ m) :
    heatBathLaplacian r c = (m.choose 2 : ℝ) • (1 - heatBathMatrix r c) := by
  have hmpos : (m.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
  rw [heatBathMatrix_eq_one_sub_laplacian r c hm, sub_sub_cancel, smul_smul,
    mul_inv_cancel₀ hmpos, one_smul]

/-- Each complementary projection `R_θ = I - E_θ` is idempotent. -/
theorem rowPairProjComp_mul_self {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] (θ : IndexPair m) :
    rowPairProjComp r c θ * rowPairProjComp r c θ = rowPairProjComp r c θ := by
  simp only [rowPairProjComp_def, mul_sub, sub_mul, one_mul, mul_one, rowPairProj_mul_self]
  abel

/-- Each complementary projection `R_θ` is self-adjoint in `L^2(π)`. -/
theorem l2Inner_rowPairProjComp_mulVec {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (θ : IndexPair m) (f g : FixedMarginSpace r c → ℝ) :
    l2Inner (uniformDist (FixedMarginSpace r c)) (rowPairProjComp r c θ *ᵥ f) g =
      l2Inner (uniformDist (FixedMarginSpace r c)) f (rowPairProjComp r c θ *ᵥ g) := by
  rw [rowPairProjComp_def, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.one_mulVec, l2Inner_sub_left, l2Inner_sub_right, l2Inner_rowPairProj_mulVec]

/-- Because `R_θ` is a self-adjoint projection, `⟨f, R_θ f⟩ = ⟨R_θ f, R_θ f⟩`. -/
theorem l2Inner_self_rowPairProjComp {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] (θ : IndexPair m) (f : FixedMarginSpace r c → ℝ) :
    l2Inner (uniformDist (FixedMarginSpace r c)) f (rowPairProjComp r c θ *ᵥ f) =
      l2Inner (uniformDist (FixedMarginSpace r c))
        (rowPairProjComp r c θ *ᵥ f) (rowPairProjComp r c θ *ᵥ f) := by
  calc
    l2Inner (uniformDist (FixedMarginSpace r c)) f (rowPairProjComp r c θ *ᵥ f)
        = l2Inner (uniformDist (FixedMarginSpace r c)) f
            ((rowPairProjComp r c θ * rowPairProjComp r c θ) *ᵥ f) := by
          rw [rowPairProjComp_mul_self]
    _ = l2Inner (uniformDist (FixedMarginSpace r c)) f
            (rowPairProjComp r c θ *ᵥ (rowPairProjComp r c θ *ᵥ f)) := by
          rw [Matrix.mulVec_mulVec]
    _ = l2Inner (uniformDist (FixedMarginSpace r c))
            (rowPairProjComp r c θ *ᵥ f) (rowPairProjComp r c θ *ᵥ f) := by
          rw [← l2Inner_rowPairProjComp_mulVec]

/-- Quadratic form of the heat-bath Laplacian: `⟨f, Q_H f⟩ = ∑_θ ⟨R_θ f, R_θ f⟩`. -/
theorem l2Inner_heatBathLaplacian_eq_sum {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] (f : FixedMarginSpace r c → ℝ) :
    l2Inner (uniformDist (FixedMarginSpace r c)) f (heatBathLaplacian r c *ᵥ f) =
      ∑ θ : IndexPair m,
        l2Inner (uniformDist (FixedMarginSpace r c))
          (rowPairProjComp r c θ *ᵥ f) (rowPairProjComp r c θ *ᵥ f) := by
  rw [heatBathLaplacian_def, Matrix.sum_mulVec, l2Inner_sum_right]
  refine Finset.sum_congr rfl fun θ _ ↦ l2Inner_self_rowPairProjComp r c θ f

/-- Expansion of `‖Q_H f‖_2^2 = ∑_{θ, θ'} ⟨R_θ f, R_{θ'} f⟩`. -/
theorem l2Inner_heatBathLaplacian_sq {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (f : FixedMarginSpace r c → ℝ) :
    l2Inner (uniformDist (FixedMarginSpace r c))
        (heatBathLaplacian r c *ᵥ f) (heatBathLaplacian r c *ᵥ f) =
      ∑ θ : IndexPair m, ∑ θ' : IndexPair m,
        l2Inner (uniformDist (FixedMarginSpace r c))
          (rowPairProjComp r c θ *ᵥ f) (rowPairProjComp r c θ' *ᵥ f) := by
  rw [heatBathLaplacian_def, Matrix.sum_mulVec, l2Inner_sum_left]
  refine Finset.sum_congr rfl fun θ _ ↦ l2Inner_sum_right _ _ _ _

/-! ## Part 2: Disjoint-Pair Commutation -/

/-- Cardinality of the fibre of matrices agreeing with `X` outside the row set `S`. -/
private def rowFibreCard {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (S : Finset (Fin m)) (X : FixedMarginSpace r c) : ℕ :=
  (Finset.univ.filter fun Z : FixedMarginSpace r c ↦ outsideRows S Z = outsideRows S X).card

/-- Splice rows of `Y` on `S` with rows of `X` outside `S`. -/
private def spliceRows {m n : ℕ} (S : Finset (Fin m))
    (X Y : Matrix (Fin m) (Fin n) Bool) : Matrix (Fin m) (Fin n) Bool :=
  Matrix.of fun i j ↦ if i ∈ S then Y i j else X i j

private theorem rowSum_spliceRows {m n : ℕ} (S : Finset (Fin m))
    (X Y : Matrix (Fin m) (Fin n) Bool) (i : Fin m) :
    rowSum (spliceRows S X Y) i = if i ∈ S then rowSum Y i else rowSum X i := by
  by_cases hi : i ∈ S <;> simp [rowSum_apply, spliceRows, hi]

private theorem colSum_split_finset {m n : ℕ} (S : Finset (Fin m))
    (X : Matrix (Fin m) (Fin n) Bool) (j : Fin n) :
    colSum X j =
      (∑ i ∈ S, if X i j then 1 else 0) + (∑ i ∈ Sᶜ, if X i j then 1 else 0) := by
  rw [colSum_apply, ← Finset.sum_union disjoint_compl_right, Finset.union_compl]

private theorem colSum_spliceRows {m n : ℕ} (S : Finset (Fin m))
    (X Y : Matrix (Fin m) (Fin n) Bool) (j : Fin n) :
    colSum (spliceRows S X Y) j =
      (∑ i ∈ S, if Y i j then 1 else 0) + (∑ i ∈ Sᶜ, if X i j then 1 else 0) := by
  rw [colSum_split_finset S]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ by simp [spliceRows, hi]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ∉ S := Finset.mem_compl.mp hi
    simp [spliceRows, hi']

private theorem sum_rows_eq_of_outsideRows_eq {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {S : Finset (Fin m)} {X Y : FixedMarginSpace r c}
    (h : outsideRows S X = outsideRows S Y) (j : Fin n) :
    (∑ i ∈ S, if X.1 i j then 1 else 0) = ∑ i ∈ S, if Y.1 i j then 1 else 0 := by
  have hX := colSum_split_finset S X.1 j
  have hY := colSum_split_finset S Y.1 j
  rw [colSum_val] at hX hY
  have hcompl :
      (∑ i ∈ Sᶜ, if X.1 i j then 1 else 0) = ∑ i ∈ Sᶜ, if Y.1 i j then 1 else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ∉ S := Finset.mem_compl.mp hi
    have hpt := congrFun (congrFun h ⟨i, hi'⟩) j
    simp only [outsideRows_apply] at hpt
    rw [hpt]
  omega

private theorem spliceRows_mem_fixedMargin {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (S : Finset (Fin m)) (X Y : FixedMarginSpace r c)
    (hcol : ∀ j : Fin n, (∑ i ∈ S, if Y.1 i j then 1 else 0) =
      ∑ i ∈ S, if X.1 i j then 1 else 0) :
    (∀ i, rowSum (spliceRows S X.1 Y.1) i = r i) ∧
      (∀ j, colSum (spliceRows S X.1 Y.1) j = c j) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [rowSum_spliceRows]
    split_ifs <;> exact rowSum_val _ i
  · rw [colSum_spliceRows, hcol j, ← colSum_split_finset S X.1 j, colSum_val]

private theorem rowFibreCard_eq_of_sum_eq {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (S : Finset (Fin m)) {X Y : FixedMarginSpace r c}
    (hcol : ∀ j : Fin n, (∑ i ∈ S, if X.1 i j then 1 else 0) =
      ∑ i ∈ S, if Y.1 i j then 1 else 0) :
    rowFibreCard S X = rowFibreCard S Y := by
  refine Finset.card_bij
    (fun W hW ↦ ⟨spliceRows S Y.1 W.1,
      spliceRows_mem_fixedMargin S Y W fun j ↦ by
        have hW' : outsideRows S W = outsideRows S X := (Finset.mem_filter.mp hW).2
        rw [sum_rows_eq_of_outsideRows_eq hW' j, hcol j]⟩)
    (fun W _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      funext i j
      simp [outsideRows_apply, spliceRows, i.2]⟩)
    (fun W₁ hW₁ W₂ hW₂ hEq ↦ by
      have h1 : outsideRows S W₁ = outsideRows S X := (Finset.mem_filter.mp hW₁).2
      have h2 : outsideRows S W₂ = outsideRows S X := (Finset.mem_filter.mp hW₂).2
      apply Subtype.ext
      ext i j
      by_cases hi : i ∈ S
      · have hpt := congrFun (congrFun (congrArg Subtype.val hEq) i) j
        simpa [spliceRows, hi] using hpt
      · have p1 := congrFun (congrFun h1 ⟨i, hi⟩) j
        have p2 := congrFun (congrFun h2 ⟨i, hi⟩) j
        simpa [outsideRows_apply] using p1.trans p2.symm)
    (fun W' hW' ↦ by
      have hW'' : outsideRows S W' = outsideRows S Y := (Finset.mem_filter.mp hW').2
      refine ⟨⟨spliceRows S X.1 W'.1,
        spliceRows_mem_fixedMargin S X W' fun j ↦ by
          rw [sum_rows_eq_of_outsideRows_eq hW'' j, hcol j]⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        funext i j
        simp [outsideRows_apply, spliceRows, i.2]
      · apply Subtype.ext
        ext i j
        by_cases hi : i ∈ S
        · simp [spliceRows, hi]
        · have p := congrFun (congrFun hW'' ⟨i, hi⟩) j
          simpa [spliceRows, hi, outsideRows_apply] using p.symm)

private theorem rowPairProj_apply_eq_inv_card {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] (θ : IndexPair m) (X Y : FixedMarginSpace r c) :
    rowPairProj r c θ X Y =
      if outsideRows θ.1 Y = outsideRows θ.1 X then (rowFibreCard θ.1 X : ℝ)⁻¹ else 0 := by
  rw [rowPairProj_apply]
  split_ifs with h
  · rw [uniformDist_apply, ProbabilityTheory.blockMass_def]
    simp only [uniformDist_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Fintype.card (FixedMarginSpace r c) : ℝ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    rw [rowFibreCard, mul_comm, div_mul_eq_div_div, div_self hcard, one_div]
  · rfl

private abbrev DisjointCompat {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (S T : Finset (Fin m)) (X Y : FixedMarginSpace r c) : Prop :=
  (∀ i, i ∉ S ∪ T → ∀ j, X.1 i j = Y.1 i j) ∧
    (∀ j : Fin n, (∑ i ∈ S, if X.1 i j then 1 else 0) = ∑ i ∈ S, if Y.1 i j then 1 else 0)

private theorem disjointCompat_symm {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {S T : Finset (Fin m)} (hd : Disjoint S T) {X Y : FixedMarginSpace r c} :
    DisjointCompat S T X Y ↔ DisjointCompat T S X Y := by
  have hdir : ∀ (A B : Finset (Fin m)), Disjoint A B →
      DisjointCompat A B X Y → DisjointCompat B A X Y := by
    intro A B hAB ⟨hout, hA⟩
    refine ⟨fun i hi j ↦ hout i (by rwa [Finset.union_comm]) j, fun j ↦ ?_⟩
    have hX := colSum_split_finset (A ∪ B) X.1 j
    have hY := colSum_split_finset (A ∪ B) Y.1 j
    rw [colSum_val, Finset.sum_union hAB] at hX hY
    have hc : (∑ i ∈ (A ∪ B)ᶜ, if X.1 i j then 1 else 0) =
        ∑ i ∈ (A ∪ B)ᶜ, if Y.1 i j then 1 else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hout i (Finset.mem_compl.mp hi) j]
    have hAj := hA j
    omega
  exact ⟨hdir S T hd, hdir T S hd.symm⟩

private theorem rowPairProj_mul_apply_of_disjoint {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] {θ θ' : IndexPair m} (hd : Disjoint θ.1 θ'.1)
    (X Y : FixedMarginSpace r c) [Decidable (DisjointCompat θ.1 θ'.1 X Y)] :
    (rowPairProj r c θ * rowPairProj r c θ') X Y =
      if DisjointCompat θ.1 θ'.1 X Y then
        (rowFibreCard θ.1 X : ℝ)⁻¹ * (rowFibreCard θ'.1 X : ℝ)⁻¹
      else 0 := by
  rw [Matrix.mul_apply]
  have hterm :
      ∀ Z : FixedMarginSpace r c,
        rowPairProj r c θ X Z * rowPairProj r c θ' Z Y =
          if outsideRows θ.1 Z = outsideRows θ.1 X ∧ outsideRows θ'.1 Y = outsideRows θ'.1 Z
          then (rowFibreCard θ.1 X : ℝ)⁻¹ * (rowFibreCard θ'.1 X : ℝ)⁻¹
          else 0 := by
    intro Z
    rw [rowPairProj_apply_eq_inv_card, rowPairProj_apply_eq_inv_card]
    by_cases h1 : outsideRows θ.1 Z = outsideRows θ.1 X
    · by_cases h2 : outsideRows θ'.1 Y = outsideRows θ'.1 Z
      · simp only [h1, h2, and_self, ↓reduceIte]
        have hcard : rowFibreCard θ'.1 Z = rowFibreCard θ'.1 X := by
          refine rowFibreCard_eq_of_sum_eq θ'.1 fun j ↦ ?_
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' : i ∉ θ.1 := Finset.disjoint_right.mp hd hi
          have hpt := congrFun (congrFun h1 ⟨i, hi'⟩) j
          simp only [outsideRows_apply] at hpt
          rw [hpt]
        rw [hcard]
      · simp [h1, h2]
    · simp [h1]
  simp_rw [hterm]
  split_ifs with hcompat
  · have hmem := spliceRows_mem_fixedMargin θ.1 X Y fun j ↦ (hcompat.2 j).symm
    let Z₀ : FixedMarginSpace r c := ⟨spliceRows θ.1 X.1 Y.1, hmem⟩
    have hZ₀_cond :
        outsideRows θ.1 Z₀ = outsideRows θ.1 X ∧ outsideRows θ'.1 Y = outsideRows θ'.1 Z₀ := by
      refine ⟨?_, ?_⟩
      · funext i j
        simp [Z₀, outsideRows_apply, spliceRows, i.2]
      · funext i j
        simp only [Z₀, outsideRows_apply, spliceRows, Matrix.of_apply]
        by_cases hi : i.1 ∈ θ.1
        · simp [hi]
        · have hi' : i.1 ∉ θ.1 ∪ θ'.1 := by simp [hi, i.2]
          simp [hi, (hcompat.1 i.1 hi' j).symm]
    have huniq :
        ∀ Z : FixedMarginSpace r c,
          outsideRows θ.1 Z = outsideRows θ.1 X ∧ outsideRows θ'.1 Y = outsideRows θ'.1 Z →
            Z = Z₀ := by
      intro Z ⟨h1, h2⟩
      apply Subtype.ext
      ext i j
      simp only [Z₀, spliceRows, Matrix.of_apply]
      by_cases hi : i ∈ θ.1
      · have hi' : i ∉ θ'.1 := Finset.disjoint_left.mp hd hi
        have hpt := congrFun (congrFun h2 ⟨i, hi'⟩) j
        simp only [outsideRows_apply] at hpt
        simp [hi, hpt]
      · have hpt := congrFun (congrFun h1 ⟨i, hi⟩) j
        simp only [outsideRows_apply] at hpt
        simp [hi, hpt]
    rw [Finset.sum_eq_single Z₀]
    · simp [hZ₀_cond]
    · intro Z _ hZne
      split_ifs with hcond
      · exact absurd (huniq Z hcond) hZne
      · rfl
    · intro hnot
      exact absurd (Finset.mem_univ Z₀) hnot
  · refine Finset.sum_eq_zero fun Z _ ↦ ?_
    split_ifs with hcond
    · exfalso
      apply hcompat
      rcases hcond with ⟨h1, h2⟩
      refine ⟨fun i hi j ↦ ?_, fun j ↦ ?_⟩
      · have hi1 : i ∉ θ.1 := fun h ↦ hi (Finset.mem_union_left _ h)
        have hi2 : i ∉ θ'.1 := fun h ↦ hi (Finset.mem_union_right _ h)
        have p1 := congrFun (congrFun h1 ⟨i, hi1⟩) j
        have p2 := congrFun (congrFun h2 ⟨i, hi2⟩) j
        simp only [outsideRows_apply] at p1 p2
        exact p1.symm.trans p2.symm
      · have hZX := sum_rows_eq_of_outsideRows_eq h1 j
        rw [← hZX]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' : i ∉ θ'.1 := Finset.disjoint_left.mp hd hi
        have p2 := congrFun (congrFun h2 ⟨i, hi'⟩) j
        simp only [outsideRows_apply] at p2
        rw [p2]
    · rfl

/-- Disjoint two-row conditional expectations commute: `E_θ E_{θ'} = E_{θ'} E_θ`. -/
theorem rowPairProj_comm_of_disjoint {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] {θ θ' : IndexPair m} (hd : Disjoint θ.1 θ'.1) :
    rowPairProj r c θ * rowPairProj r c θ' = rowPairProj r c θ' * rowPairProj r c θ := by
  classical
  ext X Y
  simp only [rowPairProj_mul_apply_of_disjoint r c hd X Y,
    rowPairProj_mul_apply_of_disjoint r c hd.symm X Y, disjointCompat_symm hd, mul_comm]

/-- Disjoint complementary projections commute: `R_θ R_{θ'} = R_{θ'} R_θ`. -/
theorem rowPairProjComp_comm_of_disjoint {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] {θ θ' : IndexPair m} (hd : Disjoint θ.1 θ'.1) :
    rowPairProjComp r c θ * rowPairProjComp r c θ' =
      rowPairProjComp r c θ' * rowPairProjComp r c θ := by
  simp only [rowPairProjComp_def, mul_sub, sub_mul, one_mul, mul_one]
  rw [rowPairProj_comm_of_disjoint r c hd]
  abel

/-- For disjoint row pairs `θ, θ'`, `⟨R_θ f, R_{θ'} f⟩ ≥ 0`. -/
theorem l2Inner_rowPairProjComp_nonneg_of_disjoint {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] {θ θ' : IndexPair m} (hd : Disjoint θ.1 θ'.1)
    (f : FixedMarginSpace r c → ℝ) :
    0 ≤ l2Inner (uniformDist (FixedMarginSpace r c))
      (rowPairProjComp r c θ *ᵥ f) (rowPairProjComp r c θ' *ᵥ f) := by
  set R := rowPairProjComp r c θ
  set R' := rowPairProjComp r c θ'
  have hcomm : R * R' = R' * R := rowPairProjComp_comm_of_disjoint r c hd
  have hsq : R * R' * (R * R') = R * R' := by
    calc
      R * R' * (R * R') = R * (R' * R) * R' := by simp only [Matrix.mul_assoc]
      _ = R * (R * R') * R' := by rw [← hcomm]
      _ = (R * R) * (R' * R') := by simp only [Matrix.mul_assoc]
      _ = R * R' := by rw [rowPairProjComp_mul_self, rowPairProjComp_mul_self]
  have heq :
      l2Inner (uniformDist (FixedMarginSpace r c)) (R *ᵥ f) (R' *ᵥ f) =
        l2Inner (uniformDist (FixedMarginSpace r c)) ((R * R') *ᵥ f) ((R * R') *ᵥ f) := by
    calc
      l2Inner (uniformDist (FixedMarginSpace r c)) (R *ᵥ f) (R' *ᵥ f)
          = l2Inner (uniformDist (FixedMarginSpace r c)) f (R *ᵥ (R' *ᵥ f)) :=
            l2Inner_rowPairProjComp_mulVec r c θ f (R' *ᵥ f)
      _ = l2Inner (uniformDist (FixedMarginSpace r c)) f ((R * R') *ᵥ f) := by
            rw [Matrix.mulVec_mulVec]
      _ = l2Inner (uniformDist (FixedMarginSpace r c)) f ((R * R' * (R * R')) *ᵥ f) := by
            rw [hsq]
      _ = l2Inner (uniformDist (FixedMarginSpace r c)) f ((R' * R) *ᵥ ((R * R') *ᵥ f)) := by
            rw [Matrix.mulVec_mulVec, hcomm]
      _ = l2Inner (uniformDist (FixedMarginSpace r c)) f (R' *ᵥ (R *ᵥ ((R * R') *ᵥ f))) := by
            rw [← Matrix.mulVec_mulVec]
      _ = l2Inner (uniformDist (FixedMarginSpace r c)) (R' *ᵥ f) (R *ᵥ ((R * R') *ᵥ f)) := by
            rw [← l2Inner_rowPairProjComp_mulVec]
      _ = l2Inner (uniformDist (FixedMarginSpace r c)) (R *ᵥ (R' *ᵥ f)) ((R * R') *ᵥ f) := by
            rw [← l2Inner_rowPairProjComp_mulVec]
      _ = l2Inner (uniformDist (FixedMarginSpace r c)) ((R * R') *ᵥ f) ((R * R') *ᵥ f) := by
            rw [Matrix.mulVec_mulVec]
  rw [heq]
  exact l2Inner_self_nonneg (uniformDist_nonneg (FixedMarginSpace r c)) _

/-! ## Part 3: Triple Conditioning, Cauchy–Schwarz, and Lemma 4.1 -/

/-- The type of unordered triples of distinct row indices in `Fin m`. -/
abbrev IndexTriple (m : ℕ) : Type :=
  {T : Finset (Fin m) // T.card = 3}

/-- Row margins restricted to a row triple `T` in increasing order. -/
def tripleRowMargin {m : ℕ} (r : Fin m → ℕ) (T : IndexTriple m) : Fin 3 → ℕ :=
  fun k ↦ r (T.1.orderEmbOfFin T.2 k)

/-- Definitional equation for `tripleRowMargin`. -/
theorem tripleRowMargin_def {m : ℕ} (r : Fin m → ℕ) (T : IndexTriple m) :
    tripleRowMargin r T = fun k ↦ r (T.1.orderEmbOfFin T.2 k) := by rfl

/-- Evaluation of `tripleRowMargin`. -/
@[simp]
theorem tripleRowMargin_apply {m : ℕ} (r : Fin m → ℕ) (T : IndexTriple m) (k : Fin 3) :
    tripleRowMargin r T k = r (T.1.orderEmbOfFin T.2 k) := by rfl

/-- Column margins induced on a row triple `T` by a fixing `X₀ ∈ Ω(r, c)`. -/
def tripleColMargin {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (T : IndexTriple m) (X₀ : FixedMarginSpace r c) : Fin n → ℕ :=
  fun j ↦ ∑ k : Fin 3, if X₀.1 (T.1.orderEmbOfFin T.2 k) j then 1 else 0

/-- Definitional equation for `tripleColMargin`. -/
theorem tripleColMargin_def {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (T : IndexTriple m) (X₀ : FixedMarginSpace r c) :
    tripleColMargin T X₀ =
      fun j ↦ ∑ k : Fin 3, if X₀.1 (T.1.orderEmbOfFin T.2 k) j then 1 else 0 := by rfl

/-- Evaluation of `tripleColMargin`. -/
@[simp]
theorem tripleColMargin_apply {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (T : IndexTriple m) (X₀ : FixedMarginSpace r c) (j : Fin n) :
    tripleColMargin T X₀ j =
      ∑ k : Fin 3, if X₀.1 (T.1.orderEmbOfFin T.2 k) j then 1 else 0 := by rfl

private theorem sum_orderEmbOfFin_eq_sum {m : ℕ} (T : IndexTriple m) {α : Type*}
    [AddCommMonoid α] (g : Fin m → α) :
    (∑ k : Fin 3, g (T.1.orderEmbOfFin T.2 k)) = ∑ i ∈ T.1, g i := by
  rw [← Finset.sum_coe_sort T.1 g]
  refine Fintype.sum_equiv (T.1.orderIsoOfFin T.2).toEquiv
    (fun k ↦ g (T.1.orderEmbOfFin T.2 k)) (fun i ↦ g i.1) fun k ↦ rfl

/-- Equivalence between the fibre `{X ∈ Ω(r, c) // outsideRows T X = outsideRows T X₀}` and
the three-row fixed-margin space `Ω(tripleRowMargin r T, tripleColMargin T X₀)`. -/
def tripleFibreEquiv {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (T : IndexTriple m) (X₀ : FixedMarginSpace r c) :
    {X : FixedMarginSpace r c // outsideRows T.1 X = outsideRows T.1 X₀} ≃
      FixedMarginSpace (tripleRowMargin r T) (tripleColMargin T X₀) where
  toFun X :=
    ⟨Matrix.of fun k j ↦ X.1.1 (T.1.orderEmbOfFin T.2 k) j,
      fun k ↦ by
        rw [rowSum_apply, tripleRowMargin_apply, ← rowSum_val X.1 (T.1.orderEmbOfFin T.2 k),
          rowSum_apply]
        rfl,
      fun j ↦ by
        rw [colSum_apply, tripleColMargin_apply]
        have h1 :
            (∑ k : Fin 3, if (Matrix.of fun k j ↦ X.1.1 (T.1.orderEmbOfFin T.2 k) j) k j then 1
              else 0) = ∑ i ∈ T.1, if X.1.1 i j then 1 else 0 :=
          sum_orderEmbOfFin_eq_sum T (fun i ↦ if X.1.1 i j then 1 else 0)
        have h2 :
            (∑ k : Fin 3, if X₀.1 (T.1.orderEmbOfFin T.2 k) j then 1 else 0) =
              ∑ i ∈ T.1, if X₀.1 i j then 1 else 0 :=
          sum_orderEmbOfFin_eq_sum T (fun i ↦ if X₀.1 i j then 1 else 0)
        exact h1.trans ((sum_rows_eq_of_outsideRows_eq X.2 j).trans h2.symm)⟩
  invFun Y :=
    ⟨⟨Matrix.of fun i j ↦
        if hi : i ∈ T.1 then Y.1 ((T.1.orderIsoOfFin T.2).symm ⟨i, hi⟩) j else X₀.1 i j,
      fun i ↦ by
        by_cases hi : i ∈ T.1
        · set k := (T.1.orderIsoOfFin T.2).symm ⟨i, hi⟩
          have hk : T.1.orderEmbOfFin T.2 k = i := by
            change ((T.1.orderIsoOfFin T.2) k : Fin m) = i
            simp [k]
          have hrow := rowSum_val Y k
          rw [tripleRowMargin_apply, hk] at hrow
          simpa [rowSum_apply, hi, k] using hrow
        · simpa [rowSum_apply, hi] using rowSum_val X₀ i,
      fun j ↦ by
        rw [colSum_split_finset T.1]
        have hT :
            (∑ i ∈ T.1, if (Matrix.of fun i j ↦
                if hi : i ∈ T.1 then Y.1 ((T.1.orderIsoOfFin T.2).symm ⟨i, hi⟩) j
                else X₀.1 i j) i j then 1 else 0) =
              ∑ i ∈ T.1, if X₀.1 i j then 1 else 0 := by
          rw [← sum_orderEmbOfFin_eq_sum T (fun i ↦ if X₀.1 i j then 1 else 0)]
          rw [← tripleColMargin_apply T X₀ j, ← colSum_val Y j, colSum_apply]
          rw [← Finset.sum_coe_sort T.1]
          symm
          refine Fintype.sum_equiv (T.1.orderIsoOfFin T.2).toEquiv _ _ fun k ↦ ?_
          have hmem : (T.1.orderIsoOfFin T.2 k : Fin m) ∈ T.1 := (T.1.orderIsoOfFin T.2 k).2
          have hk : (T.1.orderIsoOfFin T.2).symm ⟨T.1.orderEmbOfFin T.2 k, hmem⟩ = k := by
            apply (T.1.orderIsoOfFin T.2).injective
            apply Subtype.ext
            change T.1.orderEmbOfFin T.2 _ = T.1.orderEmbOfFin T.2 k
            exact congrArg Subtype.val ((T.1.orderIsoOfFin T.2).apply_symm_apply _)
          simp [hk]
        have hTc :
            (∑ i ∈ T.1ᶜ, if (Matrix.of fun i j ↦
                if hi : i ∈ T.1 then Y.1 ((T.1.orderIsoOfFin T.2).symm ⟨i, hi⟩) j
                else X₀.1 i j) i j then 1 else 0) =
              ∑ i ∈ T.1ᶜ, if X₀.1 i j then 1 else 0 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hni : i ∉ T.1 := Finset.mem_compl.mp hi
          simp [hni]
        exact (congrArg₂ (· + ·) hT hTc).trans
          ((colSum_split_finset T.1 X₀.1 j).symm.trans (colSum_val X₀ j))⟩,
      by
        funext i j
        simp [outsideRows_apply, i.2]⟩
  left_inv X := by
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    simp only [Matrix.of_apply]
    by_cases hi : i ∈ T.1
    · have hk : T.1.orderEmbOfFin T.2 ((T.1.orderIsoOfFin T.2).symm ⟨i, hi⟩) = i := by
        change ((T.1.orderIsoOfFin T.2) ((T.1.orderIsoOfFin T.2).symm ⟨i, hi⟩) : Fin m) = i
        simp
      simp [hi, hk]
    · have hpt := congrFun (congrFun X.2 ⟨i, hi⟩) j
      simp only [outsideRows_apply] at hpt
      simp [hi, hpt]
  right_inv Y := by
    apply Subtype.ext
    ext k j
    have hmem : T.1.orderEmbOfFin T.2 k ∈ T.1 := T.1.orderEmbOfFin_mem T.2 k
    have hk : (T.1.orderIsoOfFin T.2).symm ⟨T.1.orderEmbOfFin T.2 k, hmem⟩ = k := by
      apply (T.1.orderIsoOfFin T.2).injective
      apply Subtype.ext
      change T.1.orderEmbOfFin T.2 _ = T.1.orderEmbOfFin T.2 k
      exact congrArg Subtype.val ((T.1.orderIsoOfFin T.2).apply_symm_apply _)
    simp [hk]

/-- Evaluation of `tripleFibreEquiv`. -/
@[simp]
theorem tripleFibreEquiv_apply {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (T : IndexTriple m) (X₀ : FixedMarginSpace r c)
    (X : {X : FixedMarginSpace r c // outsideRows T.1 X = outsideRows T.1 X₀})
    (k : Fin 3) (j : Fin n) :
    (tripleFibreEquiv T X₀ X).1 k j = X.1.1 (T.1.orderEmbOfFin T.2 k) j := by rfl

private def mapPairTriple {m : ℕ} (T : IndexTriple m) (η : IndexPair 3) : IndexPair m :=
  ⟨η.1.map (T.1.orderEmbOfFin T.2).toEmbedding, by simp [η.2]⟩

private theorem mapPairTriple_subset {m : ℕ} (T : IndexTriple m) (η : IndexPair 3) :
    (mapPairTriple T η).1 ⊆ T.1 := by
  intro i hi
  rcases Finset.mem_map.mp hi with ⟨k, _, rfl⟩
  exact T.1.orderEmbOfFin_mem T.2 k

private def pairTripleEquiv {m : ℕ} (T : IndexTriple m) :
    IndexPair 3 ≃ {θ : IndexPair m // θ.1 ⊆ T.1} where
  toFun η := ⟨mapPairTriple T η, mapPairTriple_subset T η⟩
  invFun θ :=
    ⟨Finset.univ.filter fun k : Fin 3 ↦ T.1.orderEmbOfFin T.2 k ∈ θ.1.1, by
      have hcard :
          (Finset.univ.filter fun k : Fin 3 ↦ T.1.orderEmbOfFin T.2 k ∈ θ.1.1).card =
            θ.1.1.card := by
        refine Finset.card_bij (fun k _ ↦ T.1.orderEmbOfFin T.2 k)
          (fun k hk ↦ (Finset.mem_filter.mp hk).2)
          (fun k₁ _ k₂ _ h ↦ (T.1.orderEmbOfFin T.2).injective h)
          (fun i hi ↦ ?_)
        have hiT : i ∈ T.1 := θ.2 hi
        have hk : T.1.orderEmbOfFin T.2 ((T.1.orderIsoOfFin T.2).symm ⟨i, hiT⟩) = i := by
          change ((T.1.orderIsoOfFin T.2) ((T.1.orderIsoOfFin T.2).symm ⟨i, hiT⟩) : Fin m) = i
          simp
        exact ⟨(T.1.orderIsoOfFin T.2).symm ⟨i, hiT⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hk] using hi⟩, hk⟩
      rw [hcard, θ.1.2]⟩
  left_inv η := by
    apply Subtype.ext
    ext k
    simp [mapPairTriple]
  right_inv θ := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    simp only [mapPairTriple, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact hk
    · intro hi
      have hiT : i ∈ T.1 := θ.2 hi
      have hk : T.1.orderEmbOfFin T.2 ((T.1.orderIsoOfFin T.2).symm ⟨i, hiT⟩) = i := by
        change ((T.1.orderIsoOfFin T.2) ((T.1.orderIsoOfFin T.2).symm ⟨i, hiT⟩) : Fin m) = i
        simp
      exact ⟨(T.1.orderIsoOfFin T.2).symm ⟨i, hiT⟩, by simpa [hk] using hi, hk⟩

private theorem outsideRows_mapPairTriple_iff {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (T : IndexTriple m) (X₀ : FixedMarginSpace r c) (η : IndexPair 3)
    (X Y : {X : FixedMarginSpace r c // outsideRows T.1 X = outsideRows T.1 X₀}) :
    outsideRows (mapPairTriple T η).1 Y.1 = outsideRows (mapPairTriple T η).1 X.1 ↔
      outsideRows η.1 (tripleFibreEquiv T X₀ Y) = outsideRows η.1 (tripleFibreEquiv T X₀ X) := by
  constructor
  · intro h
    funext k j
    have hk : T.1.orderEmbOfFin T.2 k.1 ∉ (mapPairTriple T η).1 := by
      simp [mapPairTriple, k.2]
    have hpt := congrFun (congrFun h ⟨T.1.orderEmbOfFin T.2 k.1, hk⟩) j
    simpa [outsideRows_apply, tripleFibreEquiv_apply] using hpt
  · intro h
    funext i j
    by_cases hiT : i.1 ∈ T.1
    · set k := (T.1.orderIsoOfFin T.2).symm ⟨i.1, hiT⟩
      have hk_eq : T.1.orderEmbOfFin T.2 k = i.1 := by
        change ((T.1.orderIsoOfFin T.2) k : Fin m) = i.1
        simp [k]
      have hk_not : k ∉ η.1 := by
        intro hk
        apply i.2
        rw [← hk_eq]
        exact Finset.mem_map.mpr ⟨k, hk, rfl⟩
      have hpt := congrFun (congrFun h ⟨k, hk_not⟩) j
      simpa [outsideRows_apply, tripleFibreEquiv_apply, hk_eq] using hpt
    · have pY := congrFun (congrFun Y.2 ⟨i.1, hiT⟩) j
      have pX := congrFun (congrFun X.2 ⟨i.1, hiT⟩) j
      simpa [outsideRows_apply] using pY.trans pX.symm

private theorem rowPairProj_mapPairTriple_eq {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (T : IndexTriple m) (X₀ : FixedMarginSpace r c) (η : IndexPair 3)
    (X Y : {X : FixedMarginSpace r c // outsideRows T.1 X = outsideRows T.1 X₀}) :
    rowPairProj r c (mapPairTriple T η) X.1 Y.1 =
      rowPairProj (tripleRowMargin r T) (tripleColMargin T X₀) η
        (tripleFibreEquiv T X₀ X) (tripleFibreEquiv T X₀ Y) := by
  have : Nonempty (FixedMarginSpace r c) := ⟨X₀⟩
  have : Nonempty (FixedMarginSpace (tripleRowMargin r T) (tripleColMargin T X₀)) :=
    ⟨tripleFibreEquiv T X₀ ⟨X₀, rfl⟩⟩
  rw [rowPairProj_apply_eq_inv_card, rowPairProj_apply_eq_inv_card]
  simp only [outsideRows_mapPairTriple_iff T X₀ η X Y]
  split_ifs with h
  · congr 2
    refine Finset.card_bij
      (fun Z hZ ↦ tripleFibreEquiv T X₀ ⟨Z, by
        have hZ' := (Finset.mem_filter.mp hZ).2
        funext i j
        have hi : i.1 ∉ (mapPairTriple T η).1 := fun hmem ↦ i.2 (mapPairTriple_subset T η hmem)
        have p1 := congrFun (congrFun hZ' ⟨i.1, hi⟩) j
        have p2 := congrFun (congrFun X.2 i) j
        simp only [outsideRows_apply] at p1 p2 ⊢
        exact p1.trans p2⟩)
      (fun Z hZ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (outsideRows_mapPairTriple_iff T X₀ η X ⟨Z, _⟩).mp (Finset.mem_filter.mp hZ).2⟩)
      (fun Z₁ _ Z₂ _ hEq ↦ congrArg Subtype.val ((tripleFibreEquiv T X₀).injective hEq))
      (fun W hW ↦ by
        refine ⟨((tripleFibreEquiv T X₀).symm W).1, ?_, by simp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [outsideRows_mapPairTriple_iff T X₀ η X ((tripleFibreEquiv T X₀).symm W)]
        simpa using (Finset.mem_filter.mp hW).2)
  · rfl

private theorem rowPairProjComp_mulVec_mapPairTriple {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (T : IndexTriple m) (X₀ : FixedMarginSpace r c) (η : IndexPair 3)
    (f : FixedMarginSpace r c → ℝ)
    (X : {X : FixedMarginSpace r c // outsideRows T.1 X = outsideRows T.1 X₀}) :
    (rowPairProjComp r c (mapPairTriple T η) *ᵥ f) X.1 =
      (rowPairProjComp (tripleRowMargin r T) (tripleColMargin T X₀) η *ᵥ
        (fun Z ↦ f ((tripleFibreEquiv T X₀).symm Z).1)) (tripleFibreEquiv T X₀ X) := by
  have : Nonempty (FixedMarginSpace r c) := ⟨X₀⟩
  simp only [rowPairProjComp_def, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    Equiv.symm_apply_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  have hzero :
      ∀ Y : FixedMarginSpace r c, outsideRows T.1 Y ≠ outsideRows T.1 X₀ →
        rowPairProj r c (mapPairTriple T η) X.1 Y * f Y = 0 := by
    intro Y hY
    rw [rowPairProj_apply_eq_inv_card]
    split_ifs with h
    · exfalso
      apply hY
      funext i j
      have hi : i.1 ∉ (mapPairTriple T η).1 := fun hmem ↦ i.2 (mapPairTriple_subset T η hmem)
      have p1 := congrFun (congrFun h ⟨i.1, hi⟩) j
      have p2 := congrFun (congrFun X.2 i) j
      simp only [outsideRows_apply] at p1 p2 ⊢
      exact p1.trans p2
    · simp
  have hfilt :
      (∑ Y : FixedMarginSpace r c, rowPairProj r c (mapPairTriple T η) X.1 Y * f Y) =
        ∑ Y ∈ Finset.univ.filter (fun Y ↦ outsideRows T.1 Y = outsideRows T.1 X₀),
          rowPairProj r c (mapPairTriple T η) X.1 Y * f Y :=
    (Finset.sum_subset (Finset.filter_subset _ Finset.univ)
      (fun Y _ hY ↦ hzero Y (by simpa using hY))).symm
  have hsub :
      (∑ Y ∈ Finset.univ.filter (fun Y ↦ outsideRows T.1 Y = outsideRows T.1 X₀),
          rowPairProj r c (mapPairTriple T η) X.1 Y * f Y) =
        ∑ Y : {Y : FixedMarginSpace r c // outsideRows T.1 Y = outsideRows T.1 X₀},
          rowPairProj r c (mapPairTriple T η) X.1 Y.1 * f Y.1 :=
    Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      (fun Y ↦ rowPairProj r c (mapPairTriple T η) X.1 Y * f Y)
  refine hfilt.trans (hsub.trans ?_)
  refine Fintype.sum_equiv (tripleFibreEquiv T X₀) _ _ fun Y ↦ ?_
  simp [rowPairProj_mapPairTriple_eq r c T X₀ η X Y]

/-- Cauchy–Schwarz inequality for the Laplacian `Q = c • (I - P)` of a reversible stochastic
chain whose spectral gap is at least `1 / c`: `⟨h, Q h⟩ ≤ ⟨Q h, Q h⟩`. -/
theorem laplacian_sq_ge_of_spectralGap_ge {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} {π : S → ℝ} {c : ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x)
    (hc : 0 < c) (hQ : Q = c • (1 - P)) (hgap : 1 / c ≤ P.spectralGap)
    (h : S → ℝ) :
    l2Inner π h (Q *ᵥ h) ≤ l2Inner π (Q *ᵥ h) (Q *ᵥ h) := by
  set μ : ℝ := l2Inner π h (fun _ ↦ 1)
  set h₀ : S → ℝ := fun x ↦ h x - μ
  have hP_const : P *ᵥ (fun _ ↦ μ) = fun _ ↦ μ := by
    ext x
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul,
      ((isStochasticMatrix_iff P).mp hP).2 x, one_mul]
  have hQh_eq : Q *ᵥ h = Q *ᵥ h₀ := by
    have hsub : h₀ = h - fun _ ↦ μ := rfl
    rw [hsub, hQ, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, hP_const]
    ext x
    simp
  have hinner_eq : l2Inner π h (Q *ᵥ h) = l2Inner π h₀ (Q *ᵥ h₀) := by
    rw [← hQh_eq]
    have hsub : h₀ = h - fun _ ↦ μ := rfl
    rw [hsub, l2Inner_sub_left]
    have hQconst : Q *ᵥ (fun _ ↦ μ) = 0 := by
      rw [hQ, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hP_const, sub_self,
        smul_zero]
    have horth : l2Inner π (fun _ ↦ μ) (Q *ᵥ h) = 0 := by
      rw [hQ, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, l2Inner_comm,
        l2Inner_smul_left, l2Inner_sub_left, l2Inner_mulVec_eq hrev, hP_const, sub_self, mul_zero]
    rw [horth, sub_zero]
  have hdir_eq : l2Inner π h₀ (Q *ᵥ h₀) = c * P.dirichletEnergy π h := by
    rw [← hinner_eq, hQ, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      l2Inner_comm, l2Inner_smul_left, l2Inner_comm, ← Matrix.dirichletForm_def,
      ← Matrix.dirichletEnergy_def]
  have hvar_eq : l2Var π h = l2Inner π h₀ h₀ := l2Var_eq_l2Inner_sub_mean hπ_prob h
  have hvar_le : l2Inner π h₀ h₀ ≤ l2Inner π h₀ (Q *ᵥ h₀) := by
    rw [← hvar_eq, hdir_eq]
    have h1 : (1 / c) * l2Var π h ≤ P.spectralGap * l2Var π h :=
      mul_le_mul_of_nonneg_right hgap (l2Var_nonneg hπ_prob h)
    have h2 : P.spectralGap * l2Var π h ≤ P.dirichletEnergy π h :=
      Matrix.spectralGap_mul_l2Var_le_dirichletEnergy hP hrev hπ_prob hπ h
    have h3 : (1 / c) * l2Var π h ≤ P.dirichletEnergy π h := h1.trans h2
    have h4 : c * ((1 / c) * l2Var π h) ≤ c * P.dirichletEnergy π h :=
      mul_le_mul_of_nonneg_left h3 hc.le
    simpa [one_div, mul_inv_cancel_left₀ hc.ne'] using h4
  have hcs :
      l2Inner π h₀ (Q *ᵥ h₀) ^ 2 ≤ l2Inner π h₀ h₀ * l2Inner π (Q *ᵥ h₀) (Q *ᵥ h₀) :=
    l2Inner_sq_le_mul (fun x ↦ (hπ x).le) h₀ (Q *ᵥ h₀)
  have ha_nn : 0 ≤ l2Inner π h₀ (Q *ᵥ h₀) := by
    rw [hdir_eq]
    exact mul_nonneg hc.le
      (Matrix.dirichletEnergy_nonneg hP (hrev.isStationaryMeasure hP) (fun x ↦ (hπ x).le) h)
  have hb_nn : 0 ≤ l2Inner π (Q *ᵥ h₀) (Q *ᵥ h₀) :=
    l2Inner_self_nonneg (fun x ↦ (hπ x).le) _
  rw [hinner_eq, hQh_eq]
  rcases ha_nn.eq_or_lt with ha0 | hapos
  · rw [← ha0]; exact hb_nn
  · have hmul :
        l2Inner π h₀ (Q *ᵥ h₀) * l2Inner π h₀ (Q *ᵥ h₀) ≤
          l2Inner π h₀ (Q *ᵥ h₀) * l2Inner π (Q *ᵥ h₀) (Q *ᵥ h₀) :=
      calc
        l2Inner π h₀ (Q *ᵥ h₀) * l2Inner π h₀ (Q *ᵥ h₀)
            = l2Inner π h₀ (Q *ᵥ h₀) ^ 2 := (sq _).symm
        _ ≤ l2Inner π h₀ h₀ * l2Inner π (Q *ᵥ h₀) (Q *ᵥ h₀) := hcs
        _ ≤ l2Inner π h₀ (Q *ᵥ h₀) * l2Inner π (Q *ᵥ h₀) (Q *ᵥ h₀) :=
          mul_le_mul_of_nonneg_right hvar_le hb_nn
    exact le_of_mul_le_mul_left hmul hapos

/-- On any triple `T`, the conditional three-row gap bound yields
`∑_{θ ⊆ T} ⟨R_θ f, R_θ f⟩ ≤ ∑_{θ, θ' ⊆ T} ⟨R_θ f, R_{θ'} f⟩`. -/
private theorem triple_sum_le {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] (T : IndexTriple m)
    (h3 : ∀ X₀ : FixedMarginSpace r c,
      (1 / 3 : ℝ) ≤ (heatBathMatrix (tripleRowMargin r T) (tripleColMargin T X₀)).spectralGap)
    (f : FixedMarginSpace r c → ℝ) :
    (∑ θ ∈ Finset.univ.filter (fun θ : IndexPair m ↦ θ.1 ⊆ T.1),
        l2Inner (uniformDist (FixedMarginSpace r c))
          (rowPairProjComp r c θ *ᵥ f) (rowPairProjComp r c θ *ᵥ f)) ≤
      ∑ θ ∈ Finset.univ.filter (fun θ : IndexPair m ↦ θ.1 ⊆ T.1),
        ∑ θ' ∈ Finset.univ.filter (fun θ' : IndexPair m ↦ θ'.1 ⊆ T.1),
          l2Inner (uniformDist (FixedMarginSpace r c))
            (rowPairProjComp r c θ *ᵥ f) (rowPairProjComp r c θ' *ᵥ f) := by
  set S_T : Finset (IndexPair m) := Finset.univ.filter fun θ : IndexPair m ↦ θ.1 ⊆ T.1
  set Q_T : Matrix (FixedMarginSpace r c) (FixedMarginSpace r c) ℝ :=
    ∑ θ ∈ S_T, rowPairProjComp r c θ
  have hLHS :
      (∑ θ ∈ S_T, l2Inner (uniformDist (FixedMarginSpace r c))
          (rowPairProjComp r c θ *ᵥ f) (rowPairProjComp r c θ *ᵥ f)) =
        l2Inner (uniformDist (FixedMarginSpace r c)) f (Q_T *ᵥ f) := by
    rw [Matrix.sum_mulVec, l2Inner_sum_right]
    refine Finset.sum_congr rfl fun θ _ ↦ (l2Inner_self_rowPairProjComp r c θ f).symm
  have hRHS :
      (∑ θ ∈ S_T, ∑ θ' ∈ S_T, l2Inner (uniformDist (FixedMarginSpace r c))
          (rowPairProjComp r c θ *ᵥ f) (rowPairProjComp r c θ' *ᵥ f)) =
        l2Inner (uniformDist (FixedMarginSpace r c)) (Q_T *ᵥ f) (Q_T *ᵥ f) := by
    rw [Matrix.sum_mulVec, l2Inner_sum_left]
    refine Finset.sum_congr rfl fun θ _ ↦ (l2Inner_sum_right _ _ _ _).symm
  rw [hLHS, hRHS, l2Inner_def, l2Inner_def]
  simp only [uniformDist_apply, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.sum_fiberwise_of_maps_to
        (g := outsideRows T.1) (t := Finset.univ.image (outsideRows T.1))
        (fun X _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ X)),
      ← Finset.sum_fiberwise_of_maps_to
        (g := outsideRows T.1) (t := Finset.univ.image (outsideRows T.1))
        (fun X _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ X))]
  refine Finset.sum_le_sum fun y hy ↦ ?_
  rcases Finset.mem_image.mp hy with ⟨X₀, _, rfl⟩
  set r₃ := tripleRowMargin r T
  set c₃ := tripleColMargin T X₀
  set e := tripleFibreEquiv T X₀
  set f₃ : FixedMarginSpace r₃ c₃ → ℝ := fun Z ↦ f (e.symm Z).1
  have : Nonempty (FixedMarginSpace r₃ c₃) := ⟨e ⟨X₀, rfl⟩⟩
  have hQ_eq :
      ∀ X : {X : FixedMarginSpace r c // outsideRows T.1 X = outsideRows T.1 X₀},
        (Q_T *ᵥ f) X.1 = (heatBathLaplacian r₃ c₃ *ᵥ f₃) (e X) := by
    intro X
    simp only [Q_T, heatBathLaplacian_def, Matrix.sum_mulVec, Finset.sum_apply]
    have hsub :
        (∑ θ ∈ S_T, (rowPairProjComp r c θ *ᵥ f) X.1) =
          ∑ θ : {θ : IndexPair m // θ.1 ⊆ T.1}, (rowPairProjComp r c θ.1 *ᵥ f) X.1 :=
      Finset.sum_subtype S_T
        (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
        (fun θ ↦ (rowPairProjComp r c θ *ᵥ f) X.1)
    rw [hsub]
    symm
    refine Fintype.sum_equiv (pairTripleEquiv T) _ _ fun η ↦ ?_
    exact (rowPairProjComp_mulVec_mapPairTriple r c T X₀ η f X).symm
  have hQ₃_eq : heatBathLaplacian r₃ c₃ = (3 : ℝ) • (1 - heatBathMatrix r₃ c₃) := by
    have h := heatBathLaplacian_eq_smul_one_sub r₃ c₃ (by decide : 2 ≤ 3)
    have hc3 : (Nat.choose 3 2 : ℝ) = 3 := by norm_num
    rwa [hc3] at h
  have hlap := laplacian_sq_ge_of_spectralGap_ge
    (isStochasticMatrix_heatBathMatrix r₃ c₃ (by decide : 2 ≤ 3))
    (isReversibleMeasure_heatBathMatrix r₃ c₃)
    (isProbDist_uniformDist (FixedMarginSpace r₃ c₃))
    (uniformDist_pos (FixedMarginSpace r₃ c₃))
    (by norm_num : (0 : ℝ) < 3) hQ₃_eq (h3 X₀) f₃
  rw [l2Inner_def, l2Inner_def] at hlap
  simp only [uniformDist_apply, ← Finset.mul_sum] at hlap
  have hsum3 :
      (∑ Z : FixedMarginSpace r₃ c₃, f₃ Z * (heatBathLaplacian r₃ c₃ *ᵥ f₃) Z) ≤
        ∑ Z : FixedMarginSpace r₃ c₃,
          (heatBathLaplacian r₃ c₃ *ᵥ f₃) Z * (heatBathLaplacian r₃ c₃ *ᵥ f₃) Z :=
    le_of_mul_le_mul_left hlap (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  have hL :
      (∑ X ∈ Finset.univ.filter (fun X ↦ outsideRows T.1 X = outsideRows T.1 X₀),
          f X * (Q_T *ᵥ f) X) =
        ∑ Z : FixedMarginSpace r₃ c₃, f₃ Z * (heatBathLaplacian r₃ c₃ *ᵥ f₃) Z :=
    (Finset.sum_subtype _
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      (fun X ↦ f X * (Q_T *ᵥ f) X)).trans
      (Fintype.sum_equiv e _ _ fun X ↦ by simp [f₃, hQ_eq X])
  have hR :
      (∑ X ∈ Finset.univ.filter (fun X ↦ outsideRows T.1 X = outsideRows T.1 X₀),
          (Q_T *ᵥ f) X * (Q_T *ᵥ f) X) =
        ∑ Z : FixedMarginSpace r₃ c₃,
          (heatBathLaplacian r₃ c₃ *ᵥ f₃) Z * (heatBathLaplacian r₃ c₃ *ᵥ f₃) Z :=
    (Finset.sum_subtype _
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      (fun X ↦ (Q_T *ᵥ f) X * (Q_T *ᵥ f) X)).trans
      (Fintype.sum_equiv e _ _ fun X ↦ by simp [hQ_eq X])
  rw [hL, hR]
  exact hsum3

/-- Every unordered pair `θ : IndexPair m` lies in exactly `m - 2` triples. -/
theorem card_triples_containing_pair {m : ℕ} (θ : IndexPair m) :
    (Finset.univ.filter fun T : IndexTriple m ↦ θ.1 ⊆ T.1).card = m - 2 := by
  have hcompl : (Finset.univ \ θ.1).card = m - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, θ.2]
  rw [← hcompl]
  symm
  refine Finset.card_bij
    (fun i hi ↦ (⟨insert i θ.1, by
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hi).2, θ.2]⟩ : IndexTriple m))
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_insert i θ.1⟩)
    (fun i₁ hi₁ i₂ hi₂ hEq ↦ by
      have hset : insert i₁ θ.1 = insert i₂ θ.1 := congrArg Subtype.val hEq
      have hmem : i₁ ∈ insert i₂ θ.1 := hset ▸ Finset.mem_insert_self i₁ θ.1
      rcases Finset.mem_insert.mp hmem with rfl | hθ
      · rfl
      · exact absurd hθ (Finset.mem_sdiff.mp hi₁).2)
    (fun T hT ↦ by
      have hsub : θ.1 ⊆ T.1 := (Finset.mem_filter.mp hT).2
      have hcard : (T.1 \ θ.1).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, T.2, θ.2]
      rcases Finset.card_eq_one.mp hcard with ⟨i, hi⟩
      have himem : i ∈ T.1 \ θ.1 := by rw [hi]; exact Finset.mem_singleton_self i
      refine ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp himem).2⟩, ?_⟩
      apply Subtype.ext
      change insert i θ.1 = T.1
      rw [← Finset.sdiff_union_of_subset hsub, hi, Finset.singleton_union])

/-- Two distinct non-disjoint pairs `θ ≠ θ'` lie in a unique triple `θ.1 ∪ θ'.1`. -/
private theorem card_triples_containing_two_pairs {m : ℕ} {θ θ' : IndexPair m}
    (hne : θ ≠ θ') :
    (Finset.univ.filter fun T : IndexTriple m ↦ θ.1 ⊆ T.1 ∧ θ'.1 ⊆ T.1).card =
      if Disjoint θ.1 θ'.1 then 0 else 1 := by
  by_cases hd : Disjoint θ.1 θ'.1
  · simp only [hd, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro T _ ⟨h1, h2⟩
    have hunion : θ.1 ∪ θ'.1 ⊆ T.1 := Finset.union_subset h1 h2
    have hcard := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hd, θ.2, θ'.2, T.2] at hcard
    omega
  · simp only [hd, ↓reduceIte]
    have hinter_pos : 0 < (θ.1 ∩ θ'.1).card := by
      rw [Finset.card_pos]
      exact Finset.not_disjoint_iff_nonempty_inter.mp hd
    have hinter_lt : (θ.1 ∩ θ'.1).card < 2 := by
      by_contra hge
      have hle : (θ.1 ∩ θ'.1).card ≤ 2 := by
        calc
          (θ.1 ∩ θ'.1).card ≤ θ.1.card := Finset.card_le_card Finset.inter_subset_left
          _ = 2 := θ.2
      have heq1 : θ.1 ∩ θ'.1 = θ.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have heq2 : θ.1 ∩ θ'.1 = θ'.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hne (Subtype.ext (heq1.symm.trans heq2))
    have hunion_card : (θ.1 ∪ θ'.1).card = 3 := by
      have h := Finset.card_union_add_card_inter θ.1 θ'.1
      rw [θ.2, θ'.2] at h
      omega
    let T₀ : IndexTriple m := ⟨θ.1 ∪ θ'.1, hunion_card⟩
    have hfilt :
        (Finset.univ.filter fun T : IndexTriple m ↦ θ.1 ⊆ T.1 ∧ θ'.1 ⊆ T.1) = {T₀} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        apply Subtype.ext
        exact (Finset.eq_of_subset_of_card_le (Finset.union_subset h1 h2)
          (by rw [T.2, hunion_card])).symm
      · rintro rfl
        exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩
    rw [hfilt, Finset.card_singleton]

/-- Under the three-row spectral gap hypothesis, `⟨f, Q_H f⟩ ≤ ⟨Q_H f, Q_H f⟩` for every `f`. -/
theorem l2Inner_heatBathLaplacian_le_sq_of_threeRow {m n : ℕ}
    (r : Fin m → ℕ) (c : Fin n → ℕ) [Nonempty (FixedMarginSpace r c)]
    (h3 : ∀ (T : IndexTriple m) (X₀ : FixedMarginSpace r c),
      (1 / 3 : ℝ) ≤ (heatBathMatrix (tripleRowMargin r T) (tripleColMargin T X₀)).spectralGap)
    (f : FixedMarginSpace r c → ℝ) :
    l2Inner (uniformDist (FixedMarginSpace r c)) f (heatBathLaplacian r c *ᵥ f) ≤
      l2Inner (uniformDist (FixedMarginSpace r c))
        (heatBathLaplacian r c *ᵥ f) (heatBathLaplacian r c *ᵥ f) := by
  let a : IndexPair m → IndexPair m → ℝ := fun θ θ' ↦
    l2Inner (uniformDist (FixedMarginSpace r c))
      (rowPairProjComp r c θ *ᵥ f) (rowPairProjComp r c θ' *ᵥ f)
  have htriple_sum :
      (∑ T : IndexTriple m, ∑ θ ∈ Finset.univ.filter (fun θ : IndexPair m ↦ θ.1 ⊆ T.1), a θ θ) ≤
        ∑ T : IndexTriple m,
          ∑ θ ∈ Finset.univ.filter (fun θ : IndexPair m ↦ θ.1 ⊆ T.1),
            ∑ θ' ∈ Finset.univ.filter (fun θ' : IndexPair m ↦ θ'.1 ⊆ T.1), a θ θ' :=
    Finset.sum_le_sum fun T _ ↦ triple_sum_le r c T (h3 T) f
  have hRHS_split :
      (∑ T : IndexTriple m,
          ∑ θ ∈ Finset.univ.filter (fun θ : IndexPair m ↦ θ.1 ⊆ T.1),
            ∑ θ' ∈ Finset.univ.filter (fun θ' : IndexPair m ↦ θ'.1 ⊆ T.1), a θ θ') =
        (∑ T : IndexTriple m,
            ∑ θ ∈ Finset.univ.filter (fun θ : IndexPair m ↦ θ.1 ⊆ T.1), a θ θ) +
          ∑ θ : IndexPair m, ∑ θ' : IndexPair m,
            if θ ≠ θ' ∧ ¬ Disjoint θ.1 θ'.1 then a θ θ' else 0 := by
    have hstep :
        ∀ T : IndexTriple m,
          (∑ θ ∈ Finset.univ.filter (fun θ : IndexPair m ↦ θ.1 ⊆ T.1),
              ∑ θ' ∈ Finset.univ.filter (fun θ' : IndexPair m ↦ θ'.1 ⊆ T.1), a θ θ') =
            (∑ θ ∈ Finset.univ.filter (fun θ : IndexPair m ↦ θ.1 ⊆ T.1), a θ θ) +
              ∑ θ : IndexPair m, ∑ θ' : IndexPair m,
                if θ ≠ θ' ∧ θ.1 ⊆ T.1 ∧ θ'.1 ⊆ T.1 then a θ θ' else 0 := by
      intro T
      simp only [Finset.sum_filter]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      by_cases hθ : θ.1 ⊆ T.1
      · simp only [hθ, true_and, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ θ)]
        simp only [hθ, ↓reduceIte]
        congr 1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ θ)]
        simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun θ' hθ' ↦ ?_
        have hne : θ ≠ θ' := (Finset.mem_erase.mp hθ').1.symm
        simp [hne]
      · simp [hθ]
    simp_rw [hstep, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ' _ ↦ ?_
    by_cases hne : θ = θ'
    · simp [hne]
    · simp only [hne, ne_eq, not_false_eq_true, true_and]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        card_triples_containing_two_pairs hne]
      split_ifs <;> simp
  have hoverlap_nn :
      0 ≤ ∑ θ : IndexPair m, ∑ θ' : IndexPair m,
        if θ ≠ θ' ∧ ¬ Disjoint θ.1 θ'.1 then a θ θ' else 0 := by
    linarith
  have hdisj_nn :
      0 ≤ ∑ θ : IndexPair m, ∑ θ' : IndexPair m,
        if Disjoint θ.1 θ'.1 then a θ θ' else 0 := by
    refine Finset.sum_nonneg fun θ _ ↦ Finset.sum_nonneg fun θ' _ ↦ ?_
    split_ifs with hd
    · exact l2Inner_rowPairProjComp_nonneg_of_disjoint r c hd f
    · exact le_rfl
  rw [l2Inner_heatBathLaplacian_eq_sum, l2Inner_heatBathLaplacian_sq]
  have hdecomp :
      (∑ θ : IndexPair m, ∑ θ' : IndexPair m, a θ θ') =
        (∑ θ : IndexPair m, a θ θ) +
          (∑ θ : IndexPair m, ∑ θ' : IndexPair m,
            if θ ≠ θ' ∧ ¬ Disjoint θ.1 θ'.1 then a θ θ' else 0) +
          (∑ θ : IndexPair m, ∑ θ' : IndexPair m,
            if Disjoint θ.1 θ'.1 then a θ θ' else 0) := by
    rw [add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ θ)]
    have hdiag_zero :
        (if θ ≠ θ ∧ ¬ Disjoint θ.1 θ.1 then a θ θ else 0) +
          (if Disjoint θ.1 θ.1 then a θ θ else 0) = 0 := by
      have hne0 : θ.1 ≠ ∅ := by
        intro h0
        have := θ.2
        simp [h0] at this
      simp [hne0]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ θ), hdiag_zero, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun θ' hθ' ↦ ?_
    have hne : θ ≠ θ' := (Finset.mem_erase.mp hθ').1.symm
    by_cases hd : Disjoint θ.1 θ'.1 <;> simp [hne, hd]
  change (∑ θ : IndexPair m, a θ θ) ≤ ∑ θ : IndexPair m, ∑ θ' : IndexPair m, a θ θ'
  linarith

/-- **Three-row reduction** (Lemma 4.1, `lem:three-row-reduction`): if `3 ≤ m` and every
conditioned three-row heat-bath chain has spectral gap at least `1 / 3`, then the `m`-row
heat-bath chain has spectral gap at least `(m.choose 2)⁻¹`. -/
theorem spectralGap_heatBathMatrix_of_threeRow {m n : ℕ}
    (r : Fin m → ℕ) (c : Fin n → ℕ) [Nonempty (FixedMarginSpace r c)]
    (hm : 3 ≤ m)
    (h3 : ∀ (T : IndexTriple m) (X₀ : FixedMarginSpace r c),
      (1 / 3 : ℝ) ≤ (heatBathMatrix (tripleRowMargin r T) (tripleColMargin T X₀)).spectralGap) :
    ((m.choose 2 : ℝ)⁻¹) ≤ (heatBathMatrix r c).spectralGap := by
  have hm2 : 2 ≤ m := by omega
  have hPrim := isPrimitive_heatBathMatrix r c hm2
  have hP := isStochasticMatrix_heatBathMatrix r c hm2
  have hrev := isReversibleMeasure_heatBathMatrix r c
  have hπ_prob := isProbDist_uniformDist (FixedMarginSpace r c)
  have hπ := uniformDist_pos (FixedMarginSpace r c)
  by_cases hsub : Subsingleton (FixedMarginSpace r c)
  · rw [Matrix.spectralGap_of_subsingleton hP]
    have h1 : (1 : ℝ) ≤ (m.choose 2 : ℝ) := by
      exact_mod_cast Nat.choose_pos hm2
    exact inv_le_one_of_one_le₀ h1
  · have : Nontrivial (FixedMarginSpace r c) := not_subsingleton_iff_nontrivial.mp hsub
    rw [Matrix.spectralGap_def,
      Matrix.secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ_prob hπ]
    suffices hsup :
        Finset.univ.sup' (Matrix.meanZeroFin_nonempty hπ_prob)
            (Matrix.meanZeroEigenvalues hP hrev hπ) ≤ 1 - (m.choose 2 : ℝ)⁻¹ by
      linarith
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    set lam := Matrix.meanZeroEigenvalues hP hrev hπ j
    set u : EuclideanSpace ℝ (FixedMarginSpace r c) :=
      (Matrix.meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ (FixedMarginSpace r c))
    set f : FixedMarginSpace r c → ℝ := fun X ↦ (√(uniformDist (FixedMarginSpace r c) X))⁻¹ * u X
    have hsqrt_f : (fun X ↦ √(uniformDist (FixedMarginSpace r c) X) * f X) = fun X ↦ u X := by
      ext X
      simp [f]
    have hPf : heatBathMatrix r c *ᵥ f = lam • f := by
      rw [Matrix.mulVec_eq_smul_iff_symmetrizedMarkov hπ, hsqrt_f]
      exact Matrix.mulVec_meanZeroEigenvectorBasis hP hrev hπ j
    have hQf : heatBathLaplacian r c *ᵥ f = ((m.choose 2 : ℝ) * (1 - lam)) • f := by
      rw [heatBathLaplacian_eq_smul_one_sub r c hm2, Matrix.smul_mulVec, Matrix.sub_mulVec,
        Matrix.one_mulVec, hPf]
      ext X
      simp [Pi.sub_apply, smul_eq_mul]
      ring
    have hff : l2Inner (uniformDist (FixedMarginSpace r c)) f f = 1 := by
      rw [Matrix.l2Inner_eq_inner_mul_sqrt (fun X ↦ (hπ X).le)]
      have htoLp :
          (WithLp.toLp 2 (fun X ↦ √(uniformDist (FixedMarginSpace r c) X) * f X) :
              EuclideanSpace ℝ (FixedMarginSpace r c)) = u := by
        ext X
        exact congrFun hsqrt_f X
      rw [htoLp]
      have hnorm : ‖u‖ = 1 :=
        (Matrix.meanZeroEigenvectorBasis hP hrev hπ).orthonormal.1 j
      rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
    have hineq := l2Inner_heatBathLaplacian_le_sq_of_threeRow r c h3 f
    rw [hQf, l2Inner_smul_right, l2Inner_smul_left, l2Inner_smul_right, hff, mul_one] at hineq
    have hlam_lt : lam < 1 := by
      have hle : lam ≤ (heatBathMatrix r c).secondEigenvalue := by
        rw [Matrix.secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ_prob hπ]
        exact Finset.le_sup' (Matrix.meanZeroEigenvalues hP hrev hπ) (Finset.mem_univ j)
      exact hle.trans_lt (Matrix.secondEigenvalue_lt_one_of_isPrimitive hP hPrim)
    have hc_pos : (0 : ℝ) < (m.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm2)
    have hpos : 0 < (m.choose 2 : ℝ) * (1 - lam) := mul_pos hc_pos (sub_pos.mpr hlam_lt)
    have hge1 : 1 ≤ (m.choose 2 : ℝ) * (1 - lam) := by
      have hmul : (m.choose 2 : ℝ) * (1 - lam) * 1 ≤
          (m.choose 2 : ℝ) * (1 - lam) * ((m.choose 2 : ℝ) * (1 - lam)) := by
        linarith
      exact le_of_mul_le_mul_left hmul hpos
    have hdiv : (m.choose 2 : ℝ)⁻¹ ≤ 1 - lam := by
      have := mul_le_mul_of_nonneg_left hge1 (inv_nonneg.mpr hc_pos.le)
      rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at this
    linarith

/-! ## Two-Row Base Case (`m = 2`) -/

/-- For `m = 2`, the row-pair heat-bath update resamples the entire matrix uniformly in one step
and therefore has spectral gap `1`. -/
theorem spectralGap_heatBathMatrix_two_rows {n : ℕ} (r : Fin 2 → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] :
    (heatBathMatrix r c).spectralGap = 1 := by
  have hP := isStochasticMatrix_heatBathMatrix r c le_rfl
  have hrev := isReversibleMeasure_heatBathMatrix r c
  have hπ_prob := isProbDist_uniformDist (FixedMarginSpace r c)
  have hπ := uniformDist_pos (FixedMarginSpace r c)
  by_cases hsub : Subsingleton (FixedMarginSpace r c)
  · exact Matrix.spectralGap_of_subsingleton hP
  · have : Nontrivial (FixedMarginSpace r c) := not_subsingleton_iff_nontrivial.mp hsub
    have hP_stat : ∀ X Y : FixedMarginSpace r c,
        heatBathMatrix r c X Y = uniformDist (FixedMarginSpace r c) Y := by
      intro X Y
      rw [heatBathMatrix_apply]
      have huniq : ∀ θ : IndexPair 2, θ = ⟨Finset.univ, by decide⟩ := by
        intro θ
        apply Subtype.ext
        exact Finset.eq_univ_of_card θ.1 (by simp [θ.2])
      have hsum :
          (∑ θ : IndexPair 2, rowPairProj r c θ X Y) =
            rowPairProj r c ⟨Finset.univ, by decide⟩ X Y := by
        rw [Finset.sum_eq_single ⟨Finset.univ, by decide⟩]
        · intro θ _ hne
          exact absurd (huniq θ) hne
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      rw [hsum]
      have hc2 : (Nat.choose 2 2 : ℝ) = 1 := by norm_num
      rw [hc2, inv_one, one_mul, rowPairProj_apply]
      have hout : ∀ Z : FixedMarginSpace r c,
          outsideRows (Finset.univ : Finset (Fin 2)) Z =
            outsideRows (Finset.univ : Finset (Fin 2)) X := by
        intro Z
        funext i j
        exact absurd (Finset.mem_univ i.1) i.2
      simp only [hout Y, ↓reduceIte, ProbabilityTheory.blockMass_def, hout,
        (isProbDist_iff.mp hπ_prob).2, div_one]
    have hdir_eq_var : ∀ f : FixedMarginSpace r c → ℝ,
        (heatBathMatrix r c).dirichletEnergy (uniformDist (FixedMarginSpace r c)) f =
          l2Var (uniformDist (FixedMarginSpace r c)) f := by
      intro f
      rw [Matrix.dirichletEnergy_def, Matrix.dirichletForm_def, l2Inner_sub_right, l2Var_def]
      congr 1
      have hPf : heatBathMatrix r c *ᵥ f =
          fun _ ↦ l2Inner (uniformDist (FixedMarginSpace r c)) f (fun _ ↦ 1) := by
        ext X
        simp only [Matrix.mulVec, dotProduct, hP_stat X, l2Inner_def, mul_one]
      rw [hPf, l2Inner_def, l2Inner_def]
      simp only [mul_one, sq]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun X _ ↦ by ring
    obtain ⟨f, hvar, henergy⟩ :=
      Matrix.exists_l2Var_eq_one_and_dirichletEnergy_eq_spectralGap hP hrev hπ_prob hπ
    rw [← henergy, hdir_eq_var f, hvar]

end Papers.arxiv_2606_22636
