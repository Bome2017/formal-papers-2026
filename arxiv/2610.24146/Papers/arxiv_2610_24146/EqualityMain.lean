module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Samanta, Deepshikha, Kinkar
   Chandra Das, "Energy of signed graphs and the vertex cover number", arXiv:2610.24146,
   https://arxiv.org/abs/2610.24146. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_24146.Basic
public import Papers.arxiv_2610_24146.EqualityStructure
public import Papers.arxiv_2610_24146.RookGraphs

import Papers.arxiv_2610_24146.LowerBound

/-!
# Normal Form, Additive Rook Necessity, and Main Characterization Theorem

This module completes the equality characterization for `ℰ(Γ) = 2 τ(G)` from Section 4.2
(`prop-normal`, `lem-few`, `lem-additive`, `thm-nec`) and Section 5 (`thm-main`) of Samanta,
Deepshikha, and Das (`arXiv:2610.24146`).

## Main declarations

- `exists_switch_normalForm_of_extremal_lt`: switching normal form realizing `Γ[W]` and its
  spectral parts `P = R Rᵀ - e J` and `Q = C Cᵀ - e J` when `α < |V| / 2`.
- `grid_dims_le_card_div_indepNum`: grid dimension bound `max(s, t) ≤ |V| / α`.
- `signedGridGraph_signedIso_additiveRookGraph_of_extremal_lt`: realization of `Γ[W]` as an
  additive rook graph `Rook_N(a, b)` with `N = max(s, t)` and `a ≠ 0 ∨ b ≠ 0`.
- `isSwitchingIso_additiveRookGraph_of_connected_extremal`: connected extremal graphs with
  `|V| ≥ 2` are switching-isomorphic to `Rook_N(a, b)` for some `N ≥ 2`.
- `signedEnergy_eq_two_mul_vertexCoverNum_iff`, `main_signedEnergy_bound_and_equality`: full
  lower bound `2 τ(G) ≤ ℰ(Γ)` and componentwise characterization of equality.
-/

public section

namespace Papers.arxiv_2610_24146

open SimpleGraph Matrix
open scoped InnerProductSpace

/-! ### 1. Normal Form in the Strict Case `α < n / 2` -/

section NormalForm

private lemma submatrix_rowInc_mul_transpose_apply {V : Type*} {s t : ℕ}
    {W : Matrix (Fin s) (Fin t) ℕ} (f : V → GridVertex W) (u v : V) :
    ((rowIncMatrix W).submatrix f id * ((rowIncMatrix W).submatrix f id)ᵀ) u v =
      if (f u).1.1 = (f v).1.1 then 1 else 0 := by
  have h := rowIncMatrix_mul_transpose_apply W (f u) (f v)
  rw [Matrix.mul_apply] at h ⊢
  simp [Matrix.submatrix_apply, Matrix.transpose_apply]

private lemma submatrix_colInc_mul_transpose_apply {V : Type*} {s t : ℕ}
    {W : Matrix (Fin s) (Fin t) ℕ} (f : V → GridVertex W) (u v : V) :
    ((colIncMatrix W).submatrix f id * ((colIncMatrix W).submatrix f id)ᵀ) u v =
      if (f u).1.2 = (f v).1.2 then 1 else 0 := by
  have h := colIncMatrix_mul_transpose_apply W (f u) (f v)
  rw [Matrix.mul_apply] at h ⊢
  simp [Matrix.submatrix_apply, Matrix.transpose_apply]

private lemma units_mul_units_eq_one_iff (a b : ℤˣ) :
    (a : ℝ) * (b : ℝ) = 1 ↔ a = b := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;> norm_num

private lemma units_cast_sq (a : ℤˣ) : (a : ℝ) * (a : ℝ) = 1 := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> norm_num

private lemma normalForm_of_aligned {V : Type*} [Fintype V] {S₁ : SignedGraph V}
    (hconn : S₁.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S₁ = 2 * (S₁.ground.vertexCoverNum.toNat : ℝ))
    (hlt : indepRatio S₁.ground < coverRatio S₁.ground)
    {s t : ℕ} {W : Matrix (Fin s) (Fin t) ℕ}
    (e : S₁.ground ≃g (signedGridGraph W).ground)
    (hcell : (cellGraph W).Connected)
    (θ : V → ℤˣ)
    (pHat : Fin s → EuclideanSpace ℝ V)
    (qHat : Fin t → EuclideanSpace ℝ V)
    (hp₁ : ∀ u v : V, adjPosPart S₁ u v = ⟪pHat (e u).1.1, pHat (e v).1.1⟫_ℝ)
    (hq₁ : ∀ u v : V, adjNegPart S₁ u v =
      (θ u : ℝ) * (θ v : ℝ) * ⟪qHat (e u).1.2, qHat (e v).1.2⟫_ℝ)
    (hpNorm : ∀ i : Fin s, ⟪pHat i, pHat i⟫_ℝ = coverRatio S₁.ground)
    (hqNorm : ∀ j : Fin t, ⟪qHat j, qHat j⟫_ℝ = coverRatio S₁.ground) :
    let R : Matrix V (Fin s) ℝ := (rowIncMatrix W).submatrix e id
    let C : Matrix V (Fin t) ℝ := (colIncMatrix W).submatrix e id
    let J : Matrix V V ℝ := Matrix.of fun _ _ ↦ 1
    ∃ σ : V → ℤˣ,
      (S₁.switchBy σ).adjMatrix ℝ = R * Rᵀ - C * Cᵀ ∧
        adjPosPart (S₁.switchBy σ) = R * Rᵀ - indepRatio S₁.ground • J ∧
        adjNegPart (S₁.switchBy σ) = C * Cᵀ - indepRatio S₁.ground • J ∧
        (S₁.switchBy σ).IsSignedIso (signedGridGraph W) := by
  classical
  intro R C J
  let r : V → Fin s := fun v ↦ (e v).1.1
  let c : V → Fin t := fun v ↦ (e v).1.2
  let d : ℝ := coverRatio S₁.ground
  let eval : ℝ := indepRatio S₁.ground
  have _ := hconn.nonempty
  have hd_pos : 0 < d := coverRatio_pos_of_connected hconn hcard
  have he_pos : 0 < eval := indepRatio_pos_of_connected hconn hcard
  have hde_sum : d + eval = 1 := coverRatio_add_indepRatio S₁.ground
  have hadj_iff : ∀ u v : V, S₁.ground.Adj u v ↔ Xor (r u = r v) (c u = c v) := fun u v ↦ by
    rw [← e.map_rel_iff, signedGridGraph_ground_adj_iff W]
  have hclaim2 : ∀ u v : V, r u = r v → c u = c v → θ u = θ v := by
    intro u v hr hc
    have hnadj : ¬ S₁.ground.Adj u v := by
      rw [hadj_iff]
      rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h (by first | exact hc | exact hr)
    have hPQ : adjPosPart S₁ u v = adjNegPart S₁ u v := adjPosPart_eq_adjNegPart_of_not_adj hnadj
    dsimp only [r] at hr
    dsimp only [c] at hc
    rw [hp₁ u v, hq₁ u v, hr, hc, hpNorm, hqNorm] at hPQ
    have hmul : (θ u : ℝ) * (θ v : ℝ) = 1 := by
      apply mul_right_cancel₀ hd_pos.ne'
      linarith
    exact (units_mul_units_eq_one_iff (θ u) (θ v)).mp hmul
  let Θ : Matrix V V ℝ := Matrix.diagonal fun v ↦ (θ v : ℝ)
  have hclaim3 : S₁.adjMatrix ℝ = R * Rᵀ - Θ * (C * Cᵀ) * Θ := by
    ext u v
    rw [Matrix.sub_apply, submatrix_rowInc_mul_transpose_apply e u v,
      Matrix.mul_diagonal, Matrix.diagonal_mul,
      submatrix_colInc_mul_transpose_apply e u v]
    change S₁.adjMatrix ℝ u v =
      (if r u = r v then (1 : ℝ) else 0) -
        (θ u : ℝ) * (if c u = c v then (1 : ℝ) else 0) * (θ v : ℝ)
    by_cases hr : r u = r v <;> by_cases hc : c u = c v
    · have hnadj : ¬ S₁.ground.Adj u v := by
        rw [hadj_iff]
        rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h (by first | exact hc | exact hr)
      rw [S₁.adjMatrix_apply_of_not_adj ℝ hnadj]
      simp only [hr, hc, ↓reduceIte]
      have hθ : (θ u : ℝ) * 1 * (θ v : ℝ) = 1 := by
        rw [mul_one, units_mul_units_eq_one_iff]
        exact hclaim2 u v hr hc
      linarith
    · have hadj : S₁.ground.Adj u v := (hadj_iff u v).mpr (Or.inl ⟨hr, hc⟩)
      have hP : adjPosPart S₁ u v = d := by
        dsimp only [r] at hr
        rw [hp₁ u v, hr, hpNorm]
      have hs_abs : |S₁.adjMatrix ℝ u v| = 1 := by
        rw [S₁.adjMatrix_apply_of_adj ℝ hadj]
        rcases Int.units_eq_one_or (S₁.edgeSign hadj) with h | h <;> simp [h]
      have hs_eq : S₁.adjMatrix ℝ u v = 1 := by
        rcases adjParts_pair_of_adj hconn hcard heq hadj with ⟨hPu, _⟩ | ⟨hPu, _⟩
        · have h1 : d = S₁.adjMatrix ℝ u v * d := hP.symm.trans hPu
          exact (mul_left_cancel₀ hd_pos.ne' (by linarith)).symm
        · have h1 : d = S₁.adjMatrix ℝ u v * eval := hP.symm.trans hPu
          exfalso
          have habs := congrArg abs h1
          rw [abs_mul, hs_abs, one_mul, abs_of_pos hd_pos, abs_of_pos he_pos] at habs
          exact hlt.ne habs.symm
      rw [hs_eq]
      simp only [hr, hc, ↓reduceIte]
      ring
    · have hadj : S₁.ground.Adj u v := (hadj_iff u v).mpr (Or.inr ⟨hc, hr⟩)
      have hQ : adjNegPart S₁ u v = (θ u : ℝ) * (θ v : ℝ) * d := by
        dsimp only [c] at hc
        rw [hq₁ u v, hc, hqNorm]
      have hθ_abs : |(θ u : ℝ) * (θ v : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (θ u) with hu | hu <;>
          rcases Int.units_eq_one_or (θ v) with hv | hv <;> simp [hu, hv]
      have hs_abs : |S₁.adjMatrix ℝ u v| = 1 := by
        rw [S₁.adjMatrix_apply_of_adj ℝ hadj]
        rcases Int.units_eq_one_or (S₁.edgeSign hadj) with h | h <;> simp [h]
      have hs_eq : S₁.adjMatrix ℝ u v = -((θ u : ℝ) * (θ v : ℝ)) := by
        rcases adjParts_pair_of_adj hconn hcard heq hadj with ⟨_, hQu⟩ | ⟨_, hQu⟩
        · have h1 : (θ u : ℝ) * (θ v : ℝ) * d = -(S₁.adjMatrix ℝ u v * eval) :=
            hQ.symm.trans hQu
          exfalso
          have habs := congrArg abs h1
          rw [abs_mul, hθ_abs, one_mul, abs_neg, abs_mul, hs_abs, one_mul,
            abs_of_pos hd_pos, abs_of_pos he_pos] at habs
          exact hlt.ne habs.symm
        · have h1 : (θ u : ℝ) * (θ v : ℝ) * d = -(S₁.adjMatrix ℝ u v * d) :=
            hQ.symm.trans hQu
          have h2 : -(S₁.adjMatrix ℝ u v) * d = (θ u : ℝ) * (θ v : ℝ) * d := by linarith
          linarith [mul_right_cancel₀ hd_pos.ne' h2]
      rw [hs_eq]
      simp only [hr, hc, ↓reduceIte]
      ring
    · have hnadj : ¬ S₁.ground.Adj u v := by
        rw [hadj_iff]
        rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact (by first | exact hr h | exact hc h)
      rw [S₁.adjMatrix_apply_of_not_adj ℝ hnadj]
      simp only [hr, hc, ↓reduceIte]
      ring
  let X : Matrix V V ℝ := R * Rᵀ - adjPosPart S₁
  have hX_symm : ∀ u v : V, X u v = X v u := fun u v ↦ by
    dsimp only [X]
    rw [Matrix.sub_apply, Matrix.sub_apply, submatrix_rowInc_mul_transpose_apply e u v,
      submatrix_rowInc_mul_transpose_apply e v u, adjPosPart_symm S₁ u v]
    simp only [eq_comm (a := (e u).1.1)]
  have hX_row : ∀ u v : V, X u v = (R * Rᵀ) u v - ⟪pHat (r u), pHat (r v)⟫_ℝ :=
    fun u v ↦ by simp only [X, Matrix.sub_apply, hp₁ u v, r]
  have hX_col : ∀ u v : V,
      X u v = (θ u : ℝ) * (θ v : ℝ) * (C * Cᵀ) u v -
        (θ u : ℝ) * (θ v : ℝ) * ⟪qHat (c u), qHat (c v)⟫_ℝ := by
    intro u v
    have hA : S₁.adjMatrix ℝ u v = adjPosPart S₁ u v - adjNegPart S₁ u v :=
      congrArg (fun M : Matrix V V ℝ ↦ M u v) (adjMatrix_eq_adjPosPart_sub_adjNegPart S₁)
    have h3 : S₁.adjMatrix ℝ u v = (R * Rᵀ) u v - (θ u : ℝ) * (θ v : ℝ) * (C * Cᵀ) u v := by
      have h := congrArg (fun M : Matrix V V ℝ ↦ M u v) hclaim3
      simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Θ] at h
      linarith
    have hXuv : X u v = (R * Rᵀ) u v - adjPosPart S₁ u v := rfl
    rw [hq₁ u v] at hA
    linarith
  have hclaim4_row : ∀ u u' v : V, r u = r u' → X u v = X u' v := by
    intro u u' v hrr
    rw [hX_row u v, hX_row u' v, submatrix_rowInc_mul_transpose_apply e u v,
      submatrix_rowInc_mul_transpose_apply e u' v]
    change (if r u = r v then (1 : ℝ) else 0) - ⟪pHat (r u), pHat (r v)⟫_ℝ =
      (if r u' = r v then 1 else 0) - ⟪pHat (r u'), pHat (r v)⟫_ℝ
    rw [hrr]
  have hclaim4_col : ∀ u u' v : V, c u = c u' → (θ u : ℝ) * X u v = (θ u' : ℝ) * X u' v := by
    intro u u' v hcc
    rw [hX_col u v, hX_col u' v]
    have hmul : ∀ w : V,
        (θ w : ℝ) * ((θ w : ℝ) * (θ v : ℝ) * (C * Cᵀ) w v -
          (θ w : ℝ) * (θ v : ℝ) * ⟪qHat (c w), qHat (c v)⟫_ℝ) =
          (θ v : ℝ) * (C * Cᵀ) w v - (θ v : ℝ) * ⟪qHat (c w), qHat (c v)⟫_ℝ := by
      intro w
      calc (θ w : ℝ) * ((θ w : ℝ) * (θ v : ℝ) * (C * Cᵀ) w v -
            (θ w : ℝ) * (θ v : ℝ) * ⟪qHat (c w), qHat (c v)⟫_ℝ)
        _ = ((θ w : ℝ) * (θ w : ℝ)) * ((θ v : ℝ) * (C * Cᵀ) w v -
              (θ v : ℝ) * ⟪qHat (c w), qHat (c v)⟫_ℝ) := by ring
        _ = (θ v : ℝ) * (C * Cᵀ) w v - (θ v : ℝ) * ⟪qHat (c w), qHat (c v)⟫_ℝ := by
              rw [units_cast_sq, one_mul]
    rw [hmul u, hmul u', submatrix_colInc_mul_transpose_apply e u v,
      submatrix_colInc_mul_transpose_apply e u' v]
    change (θ v : ℝ) * (if c u = c v then (1 : ℝ) else 0) -
        (θ v : ℝ) * ⟪qHat (c u), qHat (c v)⟫_ℝ =
      (θ v : ℝ) * (if c u' = c v then 1 else 0) -
        (θ v : ℝ) * ⟪qHat (c u'), qHat (c v)⟫_ℝ
    rw [hcc]
  let neighborRel : V → V → Prop := fun u u' ↦ r u = r u' ∨ c u = c u'
  have hclaim5 : ∀ u u' : V, Relation.ReflTransGen neighborRel u u' := by
    let cellMk : V → ({i : Fin s // ∃ j, 0 < W i j} ⊕ {j : Fin t // ∃ i, 0 < W i j}) :=
      fun v ↦ .inl ⟨r v, c v, (e v).2.pos⟩
    let rep : ({i : Fin s // ∃ j, 0 < W i j} ⊕ {j : Fin t // ∃ i, 0 < W i j}) → V
      | .inl i => e.symm ⟨(i.1, i.2.choose), ⟨0, i.2.choose_spec⟩⟩
      | .inr j => e.symm ⟨(j.2.choose, j.1), ⟨0, j.2.choose_spec⟩⟩
    have hrep_inl : ∀ i : {i : Fin s // ∃ j, 0 < W i j}, r (rep (.inl i)) = i.1 := fun i ↦ by
      simp [r, rep]
    have hrep_inr : ∀ j : {j : Fin t // ∃ i, 0 < W i j}, c (rep (.inr j)) = j.1 := fun j ↦ by
      simp [c, rep]
    have hwalk : ∀ {x y}, (cellGraph W).Walk x y →
        Relation.ReflTransGen neighborRel (rep x) (rep y) := by
      intro x y wk
      induction wk with
      | nil => exact .refl
      | @cons x y z hxy _ ih =>
        refine .trans ?_ ih
        rcases x with i | j <;> rcases y with i' | j'
        · exact False.elim (cellGraph_adj_inl_inl W i i' hxy)
        · have hij : 0 < W i.1 j'.1 := (cellGraph_adj_inl_inr W i j').mp hxy
          let m : V := e.symm ⟨(i.1, j'.1), ⟨0, hij⟩⟩
          have hrm : r (rep (.inl i)) = r m := by simp [r, m, hrep_inl]
          have hcm : c m = c (rep (.inr j')) := by simp [c, m, hrep_inr]
          exact .trans (.single (Or.inl hrm)) (.single (Or.inr hcm))
        · have hij : 0 < W i'.1 j.1 := (cellGraph_adj_inr_inl W j i').mp hxy
          let m : V := e.symm ⟨(i'.1, j.1), ⟨0, hij⟩⟩
          have hcm : c (rep (.inr j)) = c m := by simp [c, m, hrep_inr]
          have hrm : r m = r (rep (.inl i')) := by simp [r, m, hrep_inl]
          exact .trans (.single (Or.inr hcm)) (.single (Or.inl hrm))
        · exact False.elim (cellGraph_adj_inr_inr W j j' hxy)
    intro u u'
    obtain ⟨wk⟩ := hcell (cellMk u) (cellMk u')
    have h1 : r u = r (rep (cellMk u)) := (hrep_inl ⟨r u, c u, (e u).2.pos⟩).symm
    have h2 : r (rep (cellMk u')) = r u' := hrep_inl ⟨r u', c u', (e u').2.pos⟩
    exact .trans (.single (Or.inl h1)) (.trans (hwalk wk) (.single (Or.inl h2)))
  let inU (y : V → ℝ) : Prop :=
    (∀ u u' : V, r u = r u' → y u = y u') ∧
      (∀ u u' : V, c u = c u' → (θ u : ℝ) * y u = (θ u' : ℝ) * y u')
  have hinU_zero : ∀ y : V → ℝ, inU y → ∀ w v : V, y w = 0 → y v = 0 := by
    intro y hy w v hw
    induction hclaim5 w v with
    | refl => exact hw
    | @tail a b _ hab ih =>
      rcases hab with hrr | hcc
      · exact (hy.1 a b hrr).symm.trans ih
      · have hmul := (hy.2 a b hcc).symm
        rw [ih, mul_zero] at hmul
        calc y b = ((θ b : ℝ) * (θ b : ℝ)) * y b := by rw [units_cast_sq, one_mul]
          _ = (θ b : ℝ) * ((θ b : ℝ) * y b) := by ring
          _ = 0 := by rw [hmul, mul_zero]
  obtain ⟨w⟩ := hconn.nonempty
  have hXww : X w w = eval := by
    have hRww : (R * Rᵀ) w w = 1 := by
      rw [submatrix_rowInc_mul_transpose_apply e w w]
      simp
    have hPww : adjPosPart S₁ w w = d := adjPosPart_diag_eq_coverRatio hconn hcard heq w
    change (R * Rᵀ) w w - adjPosPart S₁ w w = eval
    linarith
  let y₀ : V → ℝ := fun v ↦ X v w / eval
  have hy₀_inU : inU y₀ := by
    refine ⟨fun a b h ↦ ?_, fun a b h ↦ ?_⟩
    · dsimp only [y₀]; rw [hclaim4_row a b w h]
    · dsimp only [y₀]
      calc (θ a : ℝ) * (X a w / eval)
        _ = ((θ a : ℝ) * X a w) / eval := by ring
        _ = ((θ b : ℝ) * X b w) / eval := by rw [hclaim4_col a b w h]
        _ = (θ b : ℝ) * (X b w / eval) := by ring
  have hy₀_w : y₀ w = 1 := by dsimp only [y₀]; rw [hXww, div_self he_pos.ne']
  have hX_rank1 : ∀ v u : V, X v u = X w u * y₀ v := by
    intro v u
    let f : V → ℝ := fun z ↦ X z u - X w u * y₀ z
    have hf_inU : inU f := by
      refine ⟨fun a b h ↦ ?_, fun a b h ↦ ?_⟩
      · dsimp only [f]; rw [hclaim4_row a b u h, hy₀_inU.1 a b h]
      · dsimp only [f]
        have h1 := hclaim4_col a b u h
        have h2 := hy₀_inU.2 a b h
        linear_combination h1 - X w u * h2
    have hfw : f w = 0 := by dsimp only [f]; rw [hy₀_w, mul_one, sub_self]
    exact sub_eq_zero.mp (hinU_zero f hf_inU w v hfw)
  have hX_fac : ∀ u v : V, X u v = eval * y₀ u * y₀ v := by
    intro u v
    have hwu : X w u = eval * y₀ u := by
      dsimp only [y₀]
      rw [hX_symm w u, mul_div_cancel₀ _ he_pos.ne']
    rw [hX_symm u v, hX_rank1 v u, hwu]
  have hy₀_pm : ∀ v : V, y₀ v = 1 ∨ y₀ v = -1 := by
    intro v
    have hXvv : X v v = eval := by
      have hRvv : (R * Rᵀ) v v = 1 := by
        rw [submatrix_rowInc_mul_transpose_apply e v v]
        simp
      have hPvv : adjPosPart S₁ v v = d := adjPosPart_diag_eq_coverRatio hconn hcard heq v
      change (R * Rᵀ) v v - adjPosPart S₁ v v = eval
      linarith
    have hsq : eval * (y₀ v ^ 2) = eval * 1 := by
      calc eval * (y₀ v ^ 2) = eval * y₀ v * y₀ v := by ring
        _ = X v v := (hX_fac v v).symm
        _ = eval := hXvv
        _ = eval * 1 := (mul_one eval).symm
    exact sq_eq_one_iff.mp (mul_left_cancel₀ he_pos.ne' hsq)
  let σ : V → ℤˣ := fun v ↦ if y₀ v = 1 then 1 else -1
  have hσ_cast : ∀ v : V, (σ v : ℝ) = y₀ v := fun v ↦ by
    rcases hy₀_pm v with h | h <;> simp [σ, h]; norm_num
  have hσ_inU : inU (fun v ↦ (σ v : ℝ)) := by
    simp_rw [hσ_cast]
    exact hy₀_inU
  have hX_σ : ∀ u v : V, X u v = eval * (σ u : ℝ) * (σ v : ℝ) := fun u v ↦ by
    rw [hσ_cast u, hσ_cast v, hX_fac u v]
  let Ds : Matrix V V ℝ := Matrix.diagonal fun v ↦ (σ v : ℝ)
  have hDXD : Ds * X * Ds = eval • J := by
    ext u v
    simp only [Ds, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.smul_apply, smul_eq_mul, J, Matrix.of_apply, mul_one]
    rw [hX_σ u v]
    calc (σ u : ℝ) * (eval * (σ u : ℝ) * (σ v : ℝ)) * (σ v : ℝ)
      _ = eval * ((σ u : ℝ) * (σ u : ℝ)) * ((σ v : ℝ) * (σ v : ℝ)) := by ring
      _ = eval := by rw [units_cast_sq, units_cast_sq, mul_one, mul_one]
  have hDRD : Ds * (R * Rᵀ) * Ds = R * Rᵀ := by
    ext u v
    simp only [Ds, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [submatrix_rowInc_mul_transpose_apply e u v]
    by_cases hr : (e u).1.1 = (e v).1.1
    · simp only [hr, ↓reduceIte, mul_one]
      have hσ : (σ u : ℝ) = (σ v : ℝ) := hσ_inU.1 u v hr
      rw [hσ, units_cast_sq]
    · simp [hr]
  have hDΘCΘD : Ds * (Θ * (C * Cᵀ) * Θ) * Ds = C * Cᵀ := by
    ext u v
    simp only [Ds, Θ, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [submatrix_colInc_mul_transpose_apply e u v]
    by_cases hc : (e u).1.2 = (e v).1.2
    · simp only [hc, ↓reduceIte, mul_one]
      have hθs : (θ u : ℝ) * (σ u : ℝ) = (θ v : ℝ) * (σ v : ℝ) := hσ_inU.2 u v hc
      calc (σ u : ℝ) * ((θ u : ℝ) * (θ v : ℝ)) * (σ v : ℝ)
        _ = ((θ u : ℝ) * (σ u : ℝ)) * ((θ v : ℝ) * (σ v : ℝ)) := by ring
        _ = ((θ v : ℝ) * (σ v : ℝ)) * ((θ v : ℝ) * (σ v : ℝ)) := by rw [hθs]
        _ = ((θ v : ℝ) * (θ v : ℝ)) * ((σ v : ℝ) * (σ v : ℝ)) := by ring
        _ = 1 := by rw [units_cast_sq, units_cast_sq, mul_one]
    · simp [hc]
  have hS₂_adj : (S₁.switchBy σ).adjMatrix ℝ = R * Rᵀ - C * Cᵀ := by
    rw [S₁.adjMatrix_switchBy σ ℝ, hclaim3, Matrix.mul_sub, Matrix.sub_mul]
    change Ds * (R * Rᵀ) * Ds - Ds * (Θ * (C * Cᵀ) * Θ) * Ds = R * Rᵀ - C * Cᵀ
    rw [hDRD, hDΘCΘD]
  have hS₂_pos : adjPosPart (S₁.switchBy σ) = R * Rᵀ - eval • J := by
    rw [(adjSwitchBy_parts S₁ σ).1]
    have hP_eq : adjPosPart S₁ = R * Rᵀ - X := by dsimp only [X]; abel
    rw [hP_eq, Matrix.mul_sub, Matrix.sub_mul]
    change Ds * (R * Rᵀ) * Ds - Ds * X * Ds = R * Rᵀ - eval • J
    rw [hDRD, hDXD]
  have hS₂_neg : adjNegPart (S₁.switchBy σ) = C * Cᵀ - eval • J := by
    have hA : (S₁.switchBy σ).adjMatrix ℝ =
        adjPosPart (S₁.switchBy σ) - adjNegPart (S₁.switchBy σ) :=
      adjMatrix_eq_adjPosPart_sub_adjNegPart (S₁.switchBy σ)
    have hsub : adjNegPart (S₁.switchBy σ) =
        adjPosPart (S₁.switchBy σ) - (S₁.switchBy σ).adjMatrix ℝ := by
      rw [hA]; abel
    rw [hsub, hS₂_pos, hS₂_adj]
    abel
  have hS₂_iso : (S₁.switchBy σ).IsSignedIso (signedGridGraph W) := by
    let φ : SignedGraph.SignedIso (S₁.switchBy σ) (signedGridGraph W) :=
      { toIso := e
        map_edgeSign' := fun {u v} h ↦ by
          have h1 : ((S₁.switchBy σ).edgeSign h : ℝ) =
              ((signedGridGraph W).edgeSign (e.map_adj_iff.mpr h) : ℝ) := by
            have heq_entry : (S₁.switchBy σ).adjMatrix ℝ u v =
                (signedGridGraph W).adjMatrix ℝ (e u) (e v) := by
              rw [hS₂_adj, Matrix.sub_apply, submatrix_rowInc_mul_transpose_apply e u v,
                submatrix_colInc_mul_transpose_apply e u v, signedGridGraph_adjMatrix_eq W,
                Matrix.sub_apply, rowIncMatrix_mul_transpose_apply W (e u) (e v),
                colIncMatrix_mul_transpose_apply W (e u) (e v)]
            rw [← (S₁.switchBy σ).adjMatrix_apply_of_adj ℝ h,
              ← (signedGridGraph W).adjMatrix_apply_of_adj ℝ (e.map_adj_iff.mpr h)]
            exact heq_entry
          exact Units.ext (Int.cast_injective h1.symm) }
    exact ⟨φ⟩
  exact ⟨σ, hS₂_adj, hS₂_pos, hS₂_neg, hS₂_iso⟩

/-- On a connected extremal signed graph with `α(G) < |V| / 2`, switching yields the normal
form `A(Γ^D) = R Rᵀ - C Cᵀ` realizing `Γ[W]`, with `P(Γ^D) = R Rᵀ - e J` and
`Q(Γ^D) = C Cᵀ - e J`. -/
theorem exists_switch_normalForm_of_extremal_lt {V : Type*} [Fintype V] {S : SignedGraph V}
    (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ))
    (hlt : indepRatio S.ground < coverRatio S.ground)
    {s t : ℕ} {W : Matrix (Fin s) (Fin t) ℕ}
    (e : S.ground ≃g (signedGridGraph W).ground)
    (hrow : ∀ u v : V, (e u).1.1 = (e v).1.1 ↔ approxP S u v)
    (hcol : ∀ u v : V, (e u).1.2 = (e v).1.2 ↔ approxQ S u v)
    (hnr : ∀ i : Fin s, ∃ j : Fin t, 0 < W i j)
    (hnc : ∀ j : Fin t, ∃ i : Fin s, 0 < W i j)
    (hcell : (cellGraph W).Connected) :
    let R : Matrix V (Fin s) ℝ := (rowIncMatrix W).submatrix e id
    let C : Matrix V (Fin t) ℝ := (colIncMatrix W).submatrix e id
    let J : Matrix V V ℝ := Matrix.of fun _ _ ↦ 1
    ∃ η : V → ℤˣ,
      (S.switchBy η).adjMatrix ℝ = R * Rᵀ - C * Cᵀ ∧
        adjPosPart (S.switchBy η) = R * Rᵀ - indepRatio S.ground • J ∧
        adjNegPart (S.switchBy η) = C * Cᵀ - indepRatio S.ground • J ∧
        S.IsSwitchingIso (signedGridGraph W) := by
  classical
  intro R C J
  let r : V → Fin s := fun v ↦ (e v).1.1
  let c : V → Fin t := fun v ↦ (e v).1.2
  let vRep : Fin s → V := fun i ↦ e.symm ⟨(i, (hnr i).choose), ⟨0, (hnr i).choose_spec⟩⟩
  let wRep : Fin t → V := fun j ↦ e.symm ⟨((hnc j).choose, j), ⟨0, (hnc j).choose_spec⟩⟩
  have hvRep : ∀ i : Fin s, r (vRep i) = i := fun i ↦ by simp [r, vRep]
  have hwRep : ∀ j : Fin t, c (wRep j) = j := fun j ↦ by simp [c, wRep]
  obtain ⟨p, hp⟩ := exists_gram_of_posSemidef (adjPosPart_posSemidef S)
  let δ : V → ℤˣ := fun u ↦ if p u = p (vRep (r u)) then 1 else -1
  let pHat : Fin s → EuclideanSpace ℝ V := fun i ↦ p (vRep i)
  have hδp : ∀ u : V, (δ u : ℝ) • p u = pHat (r u) := by
    intro u
    have hP : approxP S u (vRep (r u)) := (hrow u (vRep (r u))).mp (hvRep (r u)).symm
    have hor := (approxP_iff_gram hconn hcard heq hp u (vRep (r u))).mp hP
    by_cases heqv : p u = p (vRep (r u))
    · simp [δ, heqv, pHat]
    · have hneg : p u = -p (vRep (r u)) := hor.resolve_left heqv
      have hδu : δ u = -1 := ite_eq_right_iff.mpr fun h ↦ False.elim (heqv h)
      rw [hδu, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, hneg]
      simp [pHat]
  let S₁ := S.switchBy δ
  have hconn₁ : S₁.ground.Connected := by rwa [S.ground_switchBy δ]
  have heq₁ : signedEnergy S₁ = 2 * (S₁.ground.vertexCoverNum.toNat : ℝ) := by
    rwa [S.ground_switchBy δ, signedEnergy_switchBy]
  have hlt₁ : indepRatio S₁.ground < coverRatio S₁.ground := by
    simpa [S₁] using hlt
  have hp₁ : ∀ u v : V, adjPosPart S₁ u v = ⟪pHat (r u), pHat (r v)⟫_ℝ := by
    intro u v
    have hpart := congrArg (fun M : Matrix V V ℝ ↦ M u v) (adjSwitchBy_parts S δ).1
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hpart
    calc adjPosPart S₁ u v = (δ u : ℝ) * adjPosPart S u v * (δ v : ℝ) := hpart
      _ = (δ u : ℝ) * ⟪p u, p v⟫_ℝ * (δ v : ℝ) := by rw [hp u v]
      _ = ⟪(δ u : ℝ) • p u, (δ v : ℝ) • p v⟫_ℝ := by
            rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
      _ = ⟪pHat (r u), pHat (r v)⟫_ℝ := by rw [hδp u, hδp v]
  have hpNorm : ∀ i : Fin s, ⟪pHat i, pHat i⟫_ℝ = coverRatio S₁.ground := fun i ↦ by
    rw [real_inner_self_eq_norm_sq, coverRatio_switchBy]
    exact norm_sq_eq_coverRatio_of_gram hconn hcard heq hp (vRep i)
  obtain ⟨q₁, hq₁⟩ := exists_gram_of_posSemidef (adjNegPart_posSemidef S₁)
  let θ : V → ℤˣ := fun u ↦ if q₁ u = q₁ (wRep (c u)) then 1 else -1
  let qHat : Fin t → EuclideanSpace ℝ V := fun j ↦ q₁ (wRep j)
  have hθq : ∀ u : V, q₁ u = (θ u : ℝ) • qHat (c u) := by
    intro u
    have hQ : approxQ S₁ u (wRep (c u)) := by
      rw [approxQ_switchBy_iff]
      exact (hcol u (wRep (c u))).mp (hwRep (c u)).symm
    have hor := (approxQ_iff_gram hconn₁ hcard heq₁ hq₁ u (wRep (c u))).mp hQ
    by_cases heqv : q₁ u = q₁ (wRep (c u))
    · simp [θ, heqv, qHat]
    · have hneg : q₁ u = -q₁ (wRep (c u)) := hor.resolve_left heqv
      have hθu : θ u = -1 := ite_eq_right_iff.mpr fun h ↦ False.elim (heqv h)
      rw [hθu, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, hneg]
      simp [qHat]
  have hq₁' : ∀ u v : V,
      adjNegPart S₁ u v = (θ u : ℝ) * (θ v : ℝ) * ⟪qHat (c u), qHat (c v)⟫_ℝ := by
    intro u v
    calc adjNegPart S₁ u v = ⟪q₁ u, q₁ v⟫_ℝ := hq₁ u v
      _ = ⟪(θ u : ℝ) • qHat (c u), (θ v : ℝ) • qHat (c v)⟫_ℝ := by rw [← hθq u, ← hθq v]
      _ = (θ u : ℝ) * (θ v : ℝ) * ⟪qHat (c u), qHat (c v)⟫_ℝ := by
            rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  have hqNorm : ∀ j : Fin t, ⟪qHat j, qHat j⟫_ℝ = coverRatio S₁.ground := fun j ↦ by
    rw [real_inner_self_eq_norm_sq]
    exact norm_sq_eq_coverRatio_of_gram_neg hconn₁ hcard heq₁ hq₁ (wRep j)
  obtain ⟨σ, hA, hP, hQ, hiso⟩ := normalForm_of_aligned hconn₁ hcard heq₁ hlt₁ e hcell θ
    pHat qHat hp₁ hq₁' hpNorm hqNorm
  refine ⟨δ * σ, ?_, ?_, ?_, ?_⟩
  · rw [← S.switchBy_switchBy δ σ]; exact hA
  · rw [← S.switchBy_switchBy δ σ]
    rw [indepRatio_switchBy] at hP
    exact hP
  · rw [← S.switchBy_switchBy δ σ]
    rw [indepRatio_switchBy] at hQ
    exact hQ
  · exact (S.isSwitchingEquiv_of_switchBy δ).isSwitchingIso.trans
      ((S₁.isSwitchingEquiv_of_switchBy σ).isSwitchingIso.trans hiso.isSwitchingIso)

end NormalForm

/-! ### 2. Grid Dimension Bound and Additive Rook Realization -/

section GridBoundAndAdditive

private lemma dim_le_inv_of_psd_gram_sub_smul {V : Type*} [Finite V] {k : ℕ} (hk : 1 ≤ k)
    (M : Matrix V (Fin k) ℝ) (f : V → Fin k)
    (hM : ∀ u i, M u i = if f u = i then 1 else 0)
    (rep : Fin k → V) (hrep : ∀ i, f (rep i) = i)
    {eval : ℝ} (he_pos : 0 < eval)
    (hpsd : (M * Mᵀ - eval • Matrix.of fun (_ _ : V) ↦ (1 : ℝ)).PosSemidef) :
    (k : ℝ) ≤ 1 / eval := by
  classical
  let _ := Fintype.ofFinite V
  let J : Matrix V V ℝ := Matrix.of fun _ _ ↦ 1
  let x : V → ℝ := fun v ↦ ∑ i : Fin k, if v = rep i then 1 else 0
  have hx_sum : ∑ v : V, x v = (k : ℝ) := by
    dsimp only [x]
    rw [Finset.sum_comm]
    simp
  have hMTx : Mᵀ *ᵥ x = 1 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.one_apply, x, Finset.mul_sum]
    rw [Finset.sum_comm]
    trans ∑ i : Fin k, if i = j then (1 : ℝ) else 0
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [hM, hrep i]
    · simp
  have hquad_M : x ⬝ᵥ (M * Mᵀ) *ᵥ x = (k : ℝ) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMTx]
    simp [dotProduct]
  have hJx : J *ᵥ x = fun _ ↦ (k : ℝ) := by
    ext u
    simp only [Matrix.mulVec, dotProduct, J, Matrix.of_apply, one_mul, hx_sum]
  have hquad_J : x ⬝ᵥ (eval • J) *ᵥ x = eval * (k : ℝ) ^ 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hJx]
    calc eval * (x ⬝ᵥ fun _ ↦ (k : ℝ)) = eval * ((∑ v : V, x v) * (k : ℝ)) := by
          simp [dotProduct, Finset.sum_mul]
      _ = eval * (k : ℝ) ^ 2 := by rw [hx_sum]; ring
  have hnonneg : 0 ≤ star x ⬝ᵥ (M * Mᵀ - eval • J) *ᵥ x := hpsd.dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, dotProduct_sub, star_trivial, hquad_M, hquad_J] at hnonneg
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hmul : eval * (k : ℝ) ≤ 1 := by
    nlinarith
  exact (le_div_iff₀ he_pos).mpr (by linarith)

/-- When `α(G) < |V| / 2`, the grid board `W` has at most `|V| / α(G)` rows and at most
`|V| / α(G)` columns. -/
theorem grid_dims_le_card_div_indepNum {V : Type*} [Fintype V] {S : SignedGraph V}
    (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ))
    (hlt : indepRatio S.ground < coverRatio S.ground)
    {s t : ℕ} {W : Matrix (Fin s) (Fin t) ℕ}
    (e : S.ground ≃g (signedGridGraph W).ground)
    (hrow : ∀ u v : V, (e u).1.1 = (e v).1.1 ↔ approxP S u v)
    (hcol : ∀ u v : V, (e u).1.2 = (e v).1.2 ↔ approxQ S u v)
    (hnr : ∀ i : Fin s, ∃ j : Fin t, 0 < W i j)
    (hnc : ∀ j : Fin t, ∃ i : Fin s, 0 < W i j)
    (hcell : (cellGraph W).Connected) :
    (s : ℝ) ≤ (Fintype.card V : ℝ) / S.ground.indepNum ∧
      (t : ℝ) ≤ (Fintype.card V : ℝ) / S.ground.indepNum := by
  classical
  obtain ⟨v₀⟩ := hconn.nonempty
  have hs_pos : 1 ≤ s := Fin.pos (e v₀).1.1
  have ht_pos : 1 ≤ t := Fin.pos (e v₀).1.2
  obtain ⟨η, _, hP, hQ, _⟩ :=
    exists_switch_normalForm_of_extremal_lt hconn hcard heq hlt e hrow hcol hnr hnc hcell
  let R : Matrix V (Fin s) ℝ := (rowIncMatrix W).submatrix e id
  let C : Matrix V (Fin t) ℝ := (colIncMatrix W).submatrix e id
  let J : Matrix V V ℝ := Matrix.of fun _ _ ↦ 1
  have hR_psd : (R * Rᵀ - indepRatio S.ground • J).PosSemidef := by
    rw [← hP]; exact adjPosPart_posSemidef (S.switchBy η)
  have hC_psd : (C * Cᵀ - indepRatio S.ground • J).PosSemidef := by
    rw [← hQ]; exact adjNegPart_posSemidef (S.switchBy η)
  have he_pos : 0 < indepRatio S.ground := indepRatio_pos_of_connected hconn hcard
  have hinv : 1 / indepRatio S.ground = (Fintype.card V : ℝ) / S.ground.indepNum := by
    rw [indepRatio_def, one_div_div]
  let vRep : Fin s → V := fun i ↦ e.symm ⟨(i, (hnr i).choose), ⟨0, (hnr i).choose_spec⟩⟩
  let wRep : Fin t → V := fun j ↦ e.symm ⟨((hnc j).choose, j), ⟨0, (hnc j).choose_spec⟩⟩
  have hs_le : (s : ℝ) ≤ 1 / indepRatio S.ground :=
    dim_le_inv_of_psd_gram_sub_smul hs_pos R (fun v ↦ (e v).1.1)
      (fun u i ↦ by simp [R, Matrix.submatrix_apply, rowIncMatrix_apply])
      vRep (fun i ↦ by simp [vRep]) he_pos hR_psd
  have ht_le : (t : ℝ) ≤ 1 / indepRatio S.ground :=
    dim_le_inv_of_psd_gram_sub_smul ht_pos C (fun v ↦ (e v).1.2)
      (fun u j ↦ by simp [C, Matrix.submatrix_apply, colIncMatrix_apply])
      wRep (fun j ↦ by simp [wRep]) he_pos hC_psd
  rw [hinv] at hs_le ht_le
  exact ⟨hs_le, ht_le⟩

/-- Combined grid dimension bound `max s t ≤ |V| / α(G)` when `α(G) < |V| / 2`. -/
theorem max_grid_dims_le_card_div_indepNum {V : Type*} [Fintype V] {S : SignedGraph V}
    (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ))
    (hlt : indepRatio S.ground < coverRatio S.ground)
    {s t : ℕ} {W : Matrix (Fin s) (Fin t) ℕ}
    (e : S.ground ≃g (signedGridGraph W).ground)
    (hrow : ∀ u v : V, (e u).1.1 = (e v).1.1 ↔ approxP S u v)
    (hcol : ∀ u v : V, (e u).1.2 = (e v).1.2 ↔ approxQ S u v)
    (hnr : ∀ i : Fin s, ∃ j : Fin t, 0 < W i j)
    (hnc : ∀ j : Fin t, ∃ i : Fin s, 0 < W i j)
    (hcell : (cellGraph W).Connected) :
    (max s t : ℝ) ≤ (Fintype.card V : ℝ) / S.ground.indepNum := by
  have ⟨hs, ht⟩ :=
    grid_dims_le_card_div_indepNum hconn hcard heq hlt e hrow hcol hnr hnc hcell
  exact max_le hs ht

/-- In the strict case `α(G) < |V| / 2`, the signed grid graph `Γ[W]` is signed-isomorphic to
an additive rook graph `Rook_N(a, b)` with `N = max s t` and `a ≠ 0 ∨ b ≠ 0`. -/
theorem signedGridGraph_signedIso_additiveRookGraph_of_extremal_lt {V : Type*} [Fintype V]
    {S : SignedGraph V} (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ))
    (hlt : indepRatio S.ground < coverRatio S.ground)
    {s t : ℕ} {W : Matrix (Fin s) (Fin t) ℕ}
    (e : S.ground ≃g (signedGridGraph W).ground)
    (hrow : ∀ u v : V, (e u).1.1 = (e v).1.1 ↔ approxP S u v)
    (hcol : ∀ u v : V, (e u).1.2 = (e v).1.2 ↔ approxQ S u v)
    (hnr : ∀ i : Fin s, ∃ j : Fin t, 0 < W i j)
    (hnc : ∀ j : Fin t, ∃ i : Fin s, 0 < W i j)
    (hcell : (cellGraph W).Connected) :
    let N := max s t
    ∃ a b : Fin N → ℕ,
      (a ≠ 0 ∨ b ≠ 0) ∧ (signedGridGraph W).IsSignedIso (additiveRookGraph a b) := by
  classical
  obtain ⟨v₀⟩ := hconn.nonempty
  have hs_pos : 1 ≤ s := Fin.pos (e v₀).1.1
  have ht_pos : 1 ≤ t := Fin.pos (e v₀).1.2
  have ⟨hs_dim, ht_dim⟩ :=
    grid_dims_le_card_div_indepNum hconn hcard heq hlt e hrow hcol hnr hnc hcell
  have hcard_W : Fintype.card (GridVertex W) = Fintype.card V :=
    (Fintype.card_congr e.toEquiv).symm
  have hsum_W : ∑ i : Fin s, ∑ j : Fin t, (W i j : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast (card_gridVertex W).symm.trans hcard_W
  have hα_W : (signedGridGraph W).ground.indepNum = S.ground.indepNum :=
    (indepNum_eq_of_iso e).symm
  have hα_pos : (0 : ℝ) < S.ground.indepNum := by
    exact_mod_cast (one_le_vertexCoverNum_and_indepNum_of_connected hconn hcard).2
  have hex_iso : ∃ a b : Fin (max s t) → ℕ,
      (signedGridGraph W).IsSignedIso (additiveRookGraph a b) := by
    rcases le_or_gt s t with hst | hts
    · rw [Nat.max_eq_right hst]
      have ht_real : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
      have hdiv_le : (Fintype.card V : ℝ) / t ≤ S.ground.indepNum := by
        rw [← hsum_W, ← hα_W]
        exact div_le_indepNum_signedGridGraph W hst ht_pos
      have hle_div : (S.ground.indepNum : ℝ) ≤ (Fintype.card V : ℝ) / t := by
        rw [le_div_iff₀ ht_real, mul_comm]
        exact (le_div_iff₀ hα_pos).mp ht_dim
      have hα_eq : ((signedGridGraph W).ground.indepNum : ℝ) =
          (∑ i : Fin s, ∑ j : Fin t, (W i j : ℝ)) / t := by
        rw [hα_W, hsum_W]
        exact le_antisymm hle_div hdiv_le
      have hconst := (indepNum_signedGridGraph_eq_div_iff W hst ht_pos).mp hα_eq
      rcases lt_or_eq_of_le hst with hlt_st | rfl
      · obtain ⟨a₀, ha₀⟩ := (forall_rookWeight_eq_iff_row_const W hlt_st).mp hconst
        let a : Fin t → ℕ := fun i ↦ if h : i.1 < s then a₀ ⟨i.1, h⟩ else 0
        have hpad : padRows W = additiveMatrix a 0 := by
          ext i j
          by_cases h : i.1 < s <;> simp [padRows_apply, additiveMatrix_apply, a, h,
            fun hh : i.1 < s ↦ ha₀ ⟨i.1, hh⟩ j]
        have hiso := (signedGridGraph_padRows_iso W hlt_st.le).1
        rw [hpad, ← additiveRookGraph_def] at hiso
        exact ⟨a, 0, hiso⟩
      · obtain ⟨a, b, hab⟩ := (forall_rookWeight_eq_iff_add_nat W).mp hconst
        have hW_eq : W = additiveMatrix a b := by
          ext i j
          simp [additiveMatrix_apply, hab]
        rw [hW_eq, ← additiveRookGraph_def]
        exact ⟨a, b, .refl _⟩
    · rw [Nat.max_eq_left hts.le]
      have hs_real : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
      have hsum_WT : ∑ j : Fin t, ∑ i : Fin s, (Wᵀ j i : ℝ) = (Fintype.card V : ℝ) := by
        rw [← hsum_W, Finset.sum_comm]
        rfl
      obtain ⟨eT⟩ := signedGridGraph_transpose_ground_iso W
      have hα_WT : (signedGridGraph Wᵀ).ground.indepNum = S.ground.indepNum :=
        (indepNum_eq_of_iso eT).trans hα_W
      have hdiv_le : (Fintype.card V : ℝ) / s ≤ S.ground.indepNum := by
        rw [← hsum_WT, ← hα_WT]
        exact div_le_indepNum_signedGridGraph Wᵀ hts.le hs_pos
      have hle_div : (S.ground.indepNum : ℝ) ≤ (Fintype.card V : ℝ) / s := by
        rw [le_div_iff₀ hs_real, mul_comm]
        exact (le_div_iff₀ hα_pos).mp hs_dim
      have hα_eq : ((signedGridGraph Wᵀ).ground.indepNum : ℝ) =
          (∑ j : Fin t, ∑ i : Fin s, (Wᵀ j i : ℝ)) / s := by
        rw [hα_WT, hsum_WT]
        exact le_antisymm hle_div hdiv_le
      have hconst := (indepNum_signedGridGraph_eq_div_iff Wᵀ hts.le hs_pos).mp hα_eq
      obtain ⟨b₀, hb₀⟩ := (forall_rookWeight_eq_iff_row_const Wᵀ hts).mp hconst
      let b : Fin s → ℕ := fun j ↦ if h : j.1 < t then b₀ ⟨j.1, h⟩ else 0
      have hpad : padCols W = additiveMatrix 0 b := by
        ext i j
        simp only [padCols_apply, additiveMatrix_apply, Pi.zero_apply, zero_add, b]
        split_ifs with h
        · exact hb₀ ⟨j.1, h⟩ i
        · rfl
      have hiso := (signedGridGraph_padCols_iso W hts.le).1
      rw [hpad, ← additiveRookGraph_def] at hiso
      exact ⟨0, b, hiso⟩
  obtain ⟨a, b, hiso⟩ := hex_iso
  have ⟨φ⟩ := hiso
  have hcard_rook : Fintype.card (GridVertex (additiveMatrix a b)) = Fintype.card V :=
    (Fintype.card_congr φ.toIso.toEquiv).symm.trans hcard_W
  rw [card_gridVertex_additiveMatrix] at hcard_rook
  have hord_pos : 1 ≤ rookOrder a b := by
    by_contra h0
    have h0' : rookOrder a b = 0 := by omega
    rw [h0', mul_zero] at hcard_rook
    omega
  exact ⟨a, b, (one_le_rookOrder_iff a b).mp hord_pos, hiso⟩

end GridBoundAndAdditive

/-! ### 3. Necessity Theorem and Full Main Characterization -/

section MainTheorems

/-- Every connected extremal signed graph with at least two vertices is switching-isomorphic to
an additive rook graph `Rook_N(a, b)` for some `N ≥ 2` and vectors `a, b` not both zero. -/
theorem isSwitchingIso_additiveRookGraph_of_connected_extremal {V : Type*} [Fintype V]
    {S : SignedGraph V} (hconn : S.ground.Connected) (hcard : 2 ≤ Fintype.card V)
    (heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ)) :
    ∃ (N : ℕ) (_ : 2 ≤ N) (a b : Fin N → ℕ),
      (a ≠ 0 ∨ b ≠ 0) ∧ S.IsSwitchingIso (additiveRookGraph a b) := by
  rcases lt_or_eq_of_le (indepRatio_le_coverRatio hconn hcard heq) with hlt | hde
  · obtain ⟨s, t, W, e, hrow, hcol, hnr, hnc, hcell⟩ :=
      exists_signedGridGraph_of_extremal_lt hconn hcard heq hlt
    obtain ⟨_, _, _, _, hsw₁⟩ :=
      exists_switch_normalForm_of_extremal_lt hconn hcard heq hlt e hrow hcol hnr hnc hcell
    obtain ⟨a, b, hne, hiso₂⟩ :=
      signedGridGraph_signedIso_additiveRookGraph_of_extremal_lt hconn hcard heq hlt
        e hrow hcol hnr hnc hcell
    have hsw : S.IsSwitchingIso (additiveRookGraph a b) := hsw₁.trans hiso₂.isSwitchingIso
    have hN2 : 2 ≤ max s t := by
      obtain ⟨v₀⟩ := hconn.nonempty
      have hN1 : 1 ≤ max s t := le_trans (Fin.pos (e v₀).1.1) (le_max_left s t)
      by_contra hlt2
      have hN_eq : max s t = 1 := by omega
      obtain ⟨eG⟩ := hsw.ground_nonempty_iso
      have hτ0 : S.ground.vertexCoverNum.toNat = 0 := by
        rw [vertexCoverNum_toNat_eq_of_iso eG, vertexCoverNum_toNat_additiveRookGraph]
        simp [hN_eq]
      have hτ1 : 1 ≤ S.ground.vertexCoverNum.toNat :=
        (one_le_vertexCoverNum_and_indepNum_of_connected hconn hcard).1
      omega
    exact ⟨max s t, hN2, a, b, hne, hsw⟩
  · obtain ⟨a, ha, _, hsw⟩ :=
      switchingIso_rook_two_of_indepRatio_eq_coverRatio hconn hcard heq hde
    have hne : (![a, 0] : Fin 2 → ℕ) ≠ 0 ∨ (![0, 0] : Fin 2 → ℕ) ≠ 0 := Or.inl fun h ↦ by
      have h0 := congrFun h 0
      dsimp at h0
      omega
    exact ⟨2, le_rfl, ![a, 0], ![0, 0], hne, hsw⟩

/-- Equality `ℰ(Γ) = 2 τ(G)` holds if and only if every connected component of `Γ` is
switching-isomorphic to an additive rook graph `Rook_N(a, b)` with `N ≥ 1` and `a ≠ 0 ∨ b ≠ 0`. -/
theorem signedEnergy_eq_two_mul_vertexCoverNum_iff {V : Type*} [Finite V] (S : SignedGraph V) :
    signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ) ↔
      ∀ c : S.ground.ConnectedComponent,
        ∃ (N : ℕ) (_ : 1 ≤ N) (a b : Fin N → ℕ),
          (a ≠ 0 ∨ b ≠ 0) ∧ (S.induce c.supp).IsSwitchingIso (additiveRookGraph a b) := by
  classical
  let _ := Fintype.ofFinite V
  rw [signedEnergy_eq_two_mul_vertexCoverNum_iff_components S]
  constructor
  · intro hc c
    have hc_eq := hc c
    have hconn : (S.induce c.supp).ground.Connected := c.connected_toSimpleGraph
    obtain ⟨v₀, hv₀⟩ := c.nonempty_supp
    have hc_pos : 1 ≤ Fintype.card c.supp := Fintype.card_pos_iff.mpr ⟨⟨v₀, hv₀⟩⟩
    by_cases hc1 : Fintype.card c.supp = 1
    · have : Subsingleton c.supp := Fintype.card_le_one_iff_subsingleton.mp hc1.le
      let e1 : c.supp ≃ Fin 1 := Fintype.equivFinOfCardEq hc1
      let φ : SignedGraph.SignedIso (S.induce c.supp) (⊤ : SimpleGraph (Fin 1)).toAllPos :=
        { toIso :=
            { toEquiv := e1
              map_rel_iff' := fun {u v} ↦ by
                have huv : u = v := Subsingleton.elim u v
                subst huv
                simp }
          map_edgeSign' := fun {u v} h ↦ False.elim (h.ne (Subsingleton.elim u v)) }
      have hsw : (S.induce c.supp).IsSwitchingIso (additiveRookGraph ![1] ![0]) :=
        (SignedGraph.IsSignedIso.isSwitchingIso ⟨φ⟩).trans ex_members_k1_switchingIso
      have hne : (![1] : Fin 1 → ℕ) ≠ 0 ∨ (![0] : Fin 1 → ℕ) ≠ 0 := Or.inl fun h ↦ by
        have h0 := congrFun h 0
        simp at h0
      exact ⟨1, le_rfl, ![1], ![0], hne, hsw⟩
    · have hc2 : 2 ≤ Fintype.card c.supp := by omega
      obtain ⟨N, hN2, a, b, hne, hsw⟩ :=
        isSwitchingIso_additiveRookGraph_of_connected_extremal hconn hc2 hc_eq
      exact ⟨N, by omega, a, b, hne, hsw⟩
  · intro h c
    obtain ⟨N, hN, a, b, _, hsw⟩ := h c
    exact signedEnergy_additiveRookGraph hN hsw

/-- Main theorem: for every finite signed simple graph `Γ`, `2 τ(G) ≤ ℰ(Γ)`, with equality if and
only if every connected component of `Γ` is switching-isomorphic to an additive rook graph
`Rook_N(a, b)` with `N ≥ 1` and `a ≠ 0 ∨ b ≠ 0`. -/
theorem main_signedEnergy_bound_and_equality {V : Type*} [Finite V] (S : SignedGraph V) :
    2 * (S.ground.vertexCoverNum.toNat : ℝ) ≤ signedEnergy S ∧
      (signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ) ↔
        ∀ c : S.ground.ConnectedComponent,
          ∃ (N : ℕ) (_ : 1 ≤ N) (a b : Fin N → ℕ),
            (a ≠ 0 ∨ b ≠ 0) ∧ (S.induce c.supp).IsSwitchingIso (additiveRookGraph a b)) :=
  ⟨signedEnergy_ge_two_mul_vertexCoverNum S, signedEnergy_eq_two_mul_vertexCoverNum_iff S⟩

end MainTheorems

end Papers.arxiv_2610_24146
