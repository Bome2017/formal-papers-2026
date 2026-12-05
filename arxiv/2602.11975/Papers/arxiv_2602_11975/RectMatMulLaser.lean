module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Radu Curticapean, Petteri
   Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang, "Beyond Bilinear Complexity: What
   Works and What Breaks with Many Modes?", arXiv:2602.11975, https://arxiv.org/abs/2602.11975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11975.FourCliqueRank
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rectangular Matrix Multiplication Triangles, Schönhage Sum Inequality, and Product 3-Mode Laser

This module builds the reusable infrastructure for proving upper bounds on square and rectangular
matrix multiplication exponents `ω(t)` (including `ω = ω(1)`, `ω(0.5)`, and `ω(2)`) via multi-stage
3-mode Laser Method decompositions:
- `rectTriangle r s`: the 3-vertex multigraph with `r` edges `(0, 1)`, `s` edges `(0, 2)`, and `s`
  edges `(1, 2)`, whose graph tensor `T_{rectTriangle r s, N}` is isomorphic to
  `mmTensor F (N ^ s) (N ^ r) (N ^ s)`.
- `graphExponent_rectTriangle`: `graphExponent F (rectTriangle r s) = s * rectMatMulExp F (r / s)`.
- `asymp_sum_ineq_mmTensor`: rectangular Schönhage asymptotic sum inequality
  `p * B^{ω(r/s)} ≤ R` from `HasBorderRankLe (Tensor.dsum fun _ : Fin p => mmTensor F B A B) R`
  whenever `B ^ r ≤ A ^ s`, proved directly from `asymp_sum_ineq_graphTensor`.
- `exists_zeroOut_tight3_of_intGibbs`: zero-penalty integer-Gibbs 3-mode Laser Method (when
  `d₀(x) = a 0 (x 0) * a 1 (x 1) * a 2 (x 2)`, `M_ent = shannonEntropy P₀` identically).
- `exists_zeroOut_tight3_prod_of_intGibbs`: fixed-pattern product 3-mode integer-Gibbs Laser Lemma
  via direct-sum alphabet + `card_typeClass_le_two_pow_entropy` pigeonhole, together with
  `blockZeroOut_fixedPat_isRestriction` and `diag_kron_diag_isEquiv` for multi-stage chaining.
-/

namespace Papers.arxiv_2602_11975

public section

/-! ### Section 1: Rectangular Triangles, `mmTensor` Algebra & Rectangular Schönhage -/

/-- The 3-vertex multigraph with `r` edges between `0` and `1`, `s` edges between `0` and `2`, and
`s` edges between `1` and `2`. Its graph tensor of side length `N` is isomorphic to
`mmTensor F (N ^ s) (N ^ r) (N ^ s) = ⟨N ^ s, N ^ r, N ^ s⟩`. -/
@[expose, simps u v] def rectTriangle (r s : ℕ) : FinMultigraph (Fin 3) (Fin (r + s + s)) where
  u e := if e.1 < r then 0 else if e.1 < r + s then 0 else 1
  v e := if e.1 < r then 1 else if e.1 < r + s then 2 else 2
  loopless e := by split_ifs <;> decide

/-- Mode-preserving equivalence between `graphTensor F (rectTriangle r s) N` and
`mmTensor F (N ^ s) (N ^ r) (N ^ s)`. -/
theorem graphTensor_rectTriangle_isEquiv_mmTensor (F : Type*) [CommSemiring F] (r s N : ℕ) :
    IsEquiv (graphTensor F (rectTriangle r s) N) (mmTensor F (N ^ s) (N ^ r) (N ^ s)) := by
  classical
  let G := rectTriangle r s
  let fPow : ∀ k : ℕ, (Fin k → Fin N) ≃ Fin (N ^ k) := fun k =>
    (Fintype.equivFin (Fin k → Fin N)).trans
      (finCongr (by simp [Fintype.card_pi, Finset.prod_const]))
  -- Partition `G.Incident j` explicitly for `j = 0, 1, 2`.
  let e0 : G.Incident 0 ≃ Fin s ⊕ Fin r :=
    { toFun := fun inc =>
        if h : inc.1.1 < r then Sum.inr ⟨inc.1.1, h⟩
        else Sum.inl ⟨inc.1.1 - r, by
          have hinc := inc.2
          dsimp only [G, rectTriangle] at hinc
          split_ifs at hinc with h1 h2
          · exact absurd h1 h
          · omega
          · rcases hinc with h0 | h0 <;> exact absurd h0 (by decide)⟩
      invFun := fun p => match p with
        | Sum.inl k => ⟨⟨r + k.1, by omega⟩, by
            dsimp only [G, rectTriangle]
            have hk := k.2
            simp [show ¬ (r + k.1 < r) by omega, show r + k.1 < r + s by omega]⟩
        | Sum.inr k => ⟨⟨k.1, by omega⟩, by
            dsimp only [G, rectTriangle]
            have hk := k.2
            simp [hk]⟩
      left_inv := fun ⟨e, he⟩ => by
        by_cases h : e.1 < r
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte]
          apply Subtype.ext; apply Fin.ext; dsimp only; omega
      right_inv := fun p => by
        cases p with
        | inl k =>
          dsimp only
          have hk := k.2
          simp only [show ¬ (r + k.1 < r) by omega, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        | inr k =>
          dsimp only
          have hk := k.2
          simp only [hk, ↓reduceDIte] }
  let e1 : G.Incident 1 ≃ Fin r ⊕ Fin s :=
    { toFun := fun inc =>
        if h : inc.1.1 < r then Sum.inl ⟨inc.1.1, h⟩
        else Sum.inr ⟨inc.1.1 - (r + s), by
          have hinc := inc.2
          have hlt := inc.1.2
          dsimp only [G, rectTriangle] at hinc
          split_ifs at hinc with h1 h2
          · exact absurd h1 h
          · rcases hinc with h0 | h0 <;> exact absurd h0 (by decide)
          · omega⟩
      invFun := fun p => match p with
        | Sum.inl k => ⟨⟨k.1, by omega⟩, by
            dsimp only [G, rectTriangle]
            have hk := k.2
            simp [hk]⟩
        | Sum.inr k => ⟨⟨r + s + k.1, by omega⟩, by
            dsimp only [G, rectTriangle]
            have hk := k.2
            simp [show ¬ (r + s + k.1 < r) by omega, show ¬ (r + s + k.1 < r + s) by omega]⟩
      left_inv := fun ⟨e, he⟩ => by
        by_cases h : e.1 < r
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte]
          apply Subtype.ext; apply Fin.ext; dsimp only
          dsimp only [G, rectTriangle] at he
          simp only [h, ↓reduceIte] at he
          by_cases h2 : e.1 < r + s
          · simp only [h2, ↓reduceIte] at he
            rcases he with h0 | h0 <;> exact absurd h0 (by decide)
          · omega
      right_inv := fun p => by
        cases p with
        | inl k =>
          dsimp only
          have hk := k.2
          simp only [hk, ↓reduceDIte]
        | inr k =>
          dsimp only
          have hk := k.2
          simp only [show ¬ (r + s + k.1 < r) by omega, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega }
  let e2 : G.Incident 2 ≃ Fin s ⊕ Fin s :=
    { toFun := fun inc =>
        if h : inc.1.1 < r + s then Sum.inr ⟨inc.1.1 - r, by
          have hinc := inc.2
          dsimp only [G, rectTriangle] at hinc
          by_cases h1 : inc.1.1 < r
          · simp only [h1, ↓reduceIte] at hinc
            rcases hinc with h0 | h0 <;> exact absurd h0 (by decide)
          · omega⟩
        else Sum.inl ⟨inc.1.1 - (r + s), by have := inc.1.2; omega⟩
      invFun := fun p => match p with
        | Sum.inl k => ⟨⟨r + s + k.1, by omega⟩, by
            dsimp only [G, rectTriangle]
            have hk := k.2
            simp [show ¬ (r + s + k.1 < r) by omega, show ¬ (r + s + k.1 < r + s) by omega]⟩
        | Sum.inr k => ⟨⟨r + k.1, by omega⟩, by
            dsimp only [G, rectTriangle]
            have hk := k.2
            simp [show ¬ (r + k.1 < r) by omega, show r + k.1 < r + s by omega]⟩
      left_inv := fun ⟨e, he⟩ => by
        by_cases h : e.1 < r + s
        · simp only [h, ↓reduceDIte]
          apply Subtype.ext; apply Fin.ext; dsimp only
          dsimp only [G, rectTriangle] at he
          by_cases h1 : e.1 < r
          · simp only [h1, ↓reduceIte] at he
            rcases he with h0 | h0 <;> exact absurd h0 (by decide)
          · omega
        · simp only [h, ↓reduceDIte]
          apply Subtype.ext; apply Fin.ext; dsimp only; omega
      right_inv := fun p => by
        cases p with
        | inl k =>
          dsimp only
          have hk := k.2
          simp only [show ¬ (r + s + k.1 < r + s) by omega, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        | inr k =>
          dsimp only
          have hk := k.2
          simp only [show r + k.1 < r + s by omega, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega }
  let gMode : ∀ i : Fin 3, (G.Incident i → Fin N) ≃ mmModes (N ^ s) (N ^ r) (N ^ s) i :=
    fun i => match i with
    | 0 => ((Equiv.arrowCongr e0 (Equiv.refl (Fin N))).trans
        (Equiv.sumArrowEquivProdArrow _ _ _)).trans (Equiv.prodCongr (fPow s) (fPow r))
    | 1 => ((Equiv.arrowCongr e1 (Equiv.refl (Fin N))).trans
        (Equiv.sumArrowEquivProdArrow _ _ _)).trans (Equiv.prodCongr (fPow r) (fPow s))
    | 2 => ((Equiv.arrowCongr e2 (Equiv.refl (Fin N))).trans
        (Equiv.sumArrowEquivProdArrow _ _ _)).trans (Equiv.prodCongr (fPow s) (fPow s))
  refine ⟨Equiv.refl (Fin 3), fun i => (gMode i).symm, fun idx => ?_⟩
  change graphTensor F G N idx = mmTensor F (N ^ s) (N ^ r) (N ^ s) (fun i => gMode i (idx i))
  simp only [graphTensor_apply, mmTensor_apply]
  congr 1
  have hIdx : ∀ (v₁ v₂ : Fin 3) (hv : v₁ = v₂) (inc₁ : G.Incident v₁) (inc₂ : G.Incident v₂),
      inc₁.1 = inc₂.1 → idx v₁ inc₁ = idx v₂ inc₂ := by
    rintro v _ rfl ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ he
    dsimp only at he; subst he; rfl
  refine propext ⟨fun hall => ?_, fun ⟨h01, h12, h20⟩ e => ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · apply (fPow r).injective.eq_iff.mpr
      funext k
      have he := hall ⟨k.1, by omega⟩
      have hk := k.2
      have hu : G.u ⟨k.1, by omega⟩ = 0 := by simp [G, rectTriangle, hk]
      have hv : G.v ⟨k.1, by omega⟩ = 1 := by simp [G, rectTriangle, hk]
      exact (hIdx _ 0 hu _ _ rfl).symm.trans (he.trans (hIdx _ 1 hv _ _ rfl))
    · apply (fPow s).injective.eq_iff.mpr
      funext k
      have he := hall ⟨r + s + k.1, by omega⟩
      have hk := k.2
      have hn1 : ¬ (r + s + k.1 < r) := by omega
      have hn2 : ¬ (r + s + k.1 < r + s) := by omega
      have hu : G.u ⟨r + s + k.1, by omega⟩ = 1 := by simp [G, rectTriangle, hn1, hn2]
      have hv : G.v ⟨r + s + k.1, by omega⟩ = 2 := by simp [G, rectTriangle, hn1]
      exact (hIdx _ 1 hu _ _ rfl).symm.trans (he.trans (hIdx _ 2 hv _ _ rfl))
    · apply (fPow s).injective.eq_iff.mpr
      funext k
      have he := hall ⟨r + k.1, by omega⟩
      have hk := k.2
      have hn1 : ¬ (r + k.1 < r) := by omega
      have h2 : r + k.1 < r + s := by omega
      have hu : G.u ⟨r + k.1, by omega⟩ = 0 := by simp [G, rectTriangle, hn1, h2]
      have hv : G.v ⟨r + k.1, by omega⟩ = 2 := by simp [G, rectTriangle, hn1]
      exact (hIdx _ 2 hv _ _ rfl).symm.trans (he.symm.trans (hIdx _ 0 hu _ _ rfl))
  · have h01' : ∀ k : Fin r, idx 0 (e0.symm (Sum.inr k)) = idx 1 (e1.symm (Sum.inl k)) :=
      congrFun ((fPow r).injective h01)
    have h12' : ∀ k : Fin s, idx 1 (e1.symm (Sum.inr k)) = idx 2 (e2.symm (Sum.inl k)) :=
      congrFun ((fPow s).injective h12)
    have h20' : ∀ k : Fin s, idx 2 (e2.symm (Sum.inr k)) = idx 0 (e0.symm (Sum.inl k)) :=
      congrFun ((fPow s).injective h20)
    by_cases h1 : e.1 < r
    · have hu : G.u e = 0 := by simp [G, rectTriangle, h1]
      have hv : G.v e = 1 := by simp [G, rectTriangle, h1]
      exact (hIdx _ 0 hu _ _ rfl).trans
        ((h01' ⟨e.1, h1⟩).trans (hIdx _ 1 hv _ _ rfl).symm)
    · by_cases h2 : e.1 < r + s
      · have hu : G.u e = 0 := by simp [G, rectTriangle, h1, h2]
        have hv : G.v e = 2 := by simp [G, rectTriangle, h1]
        have heq : (⟨r + (e.1 - r), by omega⟩ : Fin (r + s + s)) = e :=
          Fin.ext (show r + (e.1 - r) = e.1 by omega)
        exact (hIdx _ 0 hu _ _ heq.symm).trans
          ((h20' ⟨e.1 - r, by omega⟩).symm.trans (hIdx _ 2 hv _ _ heq.symm).symm)
      · have hu : G.u e = 1 := by simp [G, rectTriangle, h1, h2]
        have hv : G.v e = 2 := by simp [G, rectTriangle, h1]
        have heq : (⟨r + s + (e.1 - (r + s)), by have := e.2; omega⟩ : Fin (r + s + s)) = e :=
          Fin.ext (show r + s + (e.1 - (r + s)) = e.1 by omega)
        exact (hIdx _ 1 hu _ _ heq.symm).trans
          ((h12' ⟨e.1 - (r + s), by have := e.2; omega⟩).trans
            (hIdx _ 2 hv _ _ heq.symm).symm)

/-- Mode-preserving Kronecker product of two `mmTensor`s:
`⟨a₁, b₁, c₁⟩ ⊗ ⟨a₂, b₂, c₂⟩ ≅ ⟨a₁ * a₂, b₁ * b₂, c₁ * c₂⟩`. -/
theorem mmTensor_kron_sameMode (F : Type*) [CommSemiring F] (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    ∃ e : ∀ i : Fin 3, (mmModes a₁ b₁ c₁ i × mmModes a₂ b₂ c₂ i) ≃
        mmModes (a₁ * a₂) (b₁ * b₂) (c₁ * c₂) i,
      ∀ idx : ∀ i : Fin 3, mmModes a₁ b₁ c₁ i × mmModes a₂ b₂ c₂ i,
        ((mmTensor F a₁ b₁ c₁).kron (mmTensor F a₂ b₂ c₂)) idx =
          mmTensor F (a₁ * a₂) (b₁ * b₂) (c₁ * c₂) (fun i => e i (idx i)) := by
  let eP : ∀ m n : ℕ, (Fin m × Fin n) ≃ Fin (m * n) := fun m n => finProdFinEquiv
  let eM : ∀ i : Fin 3, (mmModes a₁ b₁ c₁ i × mmModes a₂ b₂ c₂ i) ≃
      mmModes (a₁ * a₂) (b₁ * b₂) (c₁ * c₂) i := fun i => match i with
    | 0 => (Equiv.prodProdProdComm (Fin a₁) (Fin b₁) (Fin a₂) (Fin b₂)).trans
        (Equiv.prodCongr (eP a₁ a₂) (eP b₁ b₂))
    | 1 => (Equiv.prodProdProdComm (Fin b₁) (Fin c₁) (Fin b₂) (Fin c₂)).trans
        (Equiv.prodCongr (eP b₁ b₂) (eP c₁ c₂))
    | 2 => (Equiv.prodProdProdComm (Fin c₁) (Fin a₁) (Fin c₂) (Fin a₂)).trans
        (Equiv.prodCongr (eP c₁ c₂) (eP a₁ a₂))
  refine ⟨eM, fun idx => ?_⟩
  simp only [Tensor.kron_apply, mmTensor_apply, eM]
  change (if (idx 0).1.2 = (idx 1).1.1 ∧ (idx 1).1.2 = (idx 2).1.1 ∧ (idx 2).1.2 = (idx 0).1.1
        then (1 : F) else 0) *
      (if (idx 0).2.2 = (idx 1).2.1 ∧ (idx 1).2.2 = (idx 2).2.1 ∧ (idx 2).2.2 = (idx 0).2.1
        then 1 else 0) =
    if eP b₁ b₂ ((idx 0).1.2, (idx 0).2.2) = eP b₁ b₂ ((idx 1).1.1, (idx 1).2.1) ∧
       eP c₁ c₂ ((idx 1).1.2, (idx 1).2.2) = eP c₁ c₂ ((idx 2).1.1, (idx 2).2.1) ∧
       eP a₁ a₂ ((idx 2).1.2, (idx 2).2.2) = eP a₁ a₂ ((idx 0).1.1, (idx 0).2.1) then 1 else 0
  simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem mmTensor_kron_isEquiv (F : Type*) [CommSemiring F] (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    IsEquiv ((mmTensor F a₁ b₁ c₁).kron (mmTensor F a₂ b₂ c₂))
      (mmTensor F (a₁ * a₂) (b₁ * b₂) (c₁ * c₂)) := by
  obtain ⟨e, he⟩ := mmTensor_kron_sameMode F a₁ b₁ c₁ a₂ b₂ c₂
  exact ⟨Equiv.refl (Fin 3), fun i => (e i).symm, fun idx => he idx⟩

/-- Mode-preserving indexed Kronecker product of `mmTensor`s:
`⨂_{k : α} ⟨a k, b k, c k⟩ ≅ ⟨∏ k, a k, ∏ k, b k, ∏ k, c k⟩`. -/
theorem mmTensor_kronPi_sameMode (F : Type*) [CommSemiring F] {α : Type*} [Fintype α]
    (a b c : α → ℕ) :
    ∃ e : ∀ i : Fin 3, (∀ k : α, mmModes (a k) (b k) (c k) i) ≃
        mmModes (∏ k, a k) (∏ k, b k) (∏ k, c k) i,
      ∀ idx : ∀ i : Fin 3, ∀ k : α, mmModes (a k) (b k) (c k) i,
        Tensor.kronPi (fun k => mmTensor F (a k) (b k) (c k)) idx =
          mmTensor F (∏ k, a k) (∏ k, b k) (∏ k, c k) (fun i => e i (idx i)) := by
  classical
  let eF : ∀ f : α → ℕ, (∀ k : α, Fin (f k)) ≃ Fin (∏ k, f k) := fun f =>
    (Fintype.equivFin (∀ k : α, Fin (f k))).trans (finCongr (by simp))
  let piProd : ∀ (f g : α → ℕ), (∀ k : α, Fin (f k) × Fin (g k)) ≃
      (∀ k : α, Fin (f k)) × (∀ k : α, Fin (g k)) := fun _ _ =>
    { toFun := fun h => (fun k => (h k).1, fun k => (h k).2)
      invFun := fun p k => (p.1 k, p.2 k)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eM : ∀ i : Fin 3, (∀ k : α, mmModes (a k) (b k) (c k) i) ≃
      mmModes (∏ k, a k) (∏ k, b k) (∏ k, c k) i := fun i => match i with
    | 0 => (piProd a b).trans (Equiv.prodCongr (eF a) (eF b))
    | 1 => (piProd b c).trans (Equiv.prodCongr (eF b) (eF c))
    | 2 => (piProd c a).trans (Equiv.prodCongr (eF c) (eF a))
  refine ⟨eM, fun idx => ?_⟩
  simp only [Tensor.kronPi_apply, mmTensor_apply, eM]
  change (∏ k : α, if (idx 0 k).2 = (idx 1 k).1 ∧ (idx 1 k).2 = (idx 2 k).1 ∧
        (idx 2 k).2 = (idx 0 k).1 then (1 : F) else 0) =
    if eF b (fun k => (idx 0 k).2) = eF b (fun k => (idx 1 k).1) ∧
       eF c (fun k => (idx 1 k).2) = eF c (fun k => (idx 2 k).1) ∧
       eF a (fun k => (idx 2 k).2) = eF a (fun k => (idx 0 k).1) then 1 else 0
  simp only [Equiv.apply_eq_iff_eq, funext_iff]
  split_ifs with h
  · refine Finset.prod_eq_one fun k _ => ?_
    have hk : (idx 0 k).2 = (idx 1 k).1 ∧ (idx 1 k).2 = (idx 2 k).1 ∧
        (idx 2 k).2 = (idx 0 k).1 := ⟨h.1 k, h.2.1 k, h.2.2 k⟩
    simp [hk]
  · have hex : ∃ k : α, ¬ ((idx 0 k).2 = (idx 1 k).1 ∧ (idx 1 k).2 = (idx 2 k).1 ∧
        (idx 2 k).2 = (idx 0 k).1) := by
      by_contra hall; push Not at hall
      exact h ⟨fun k => (hall k).1, fun k => (hall k).2.1, fun k => (hall k).2.2⟩
    obtain ⟨k, hk⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simp [hk]

/-- Mode-preserving Kronecker power of `mmTensor`:
`⟨a, b, c⟩^{⊗ k} ≅ ⟨a ^ k, b ^ k, c ^ k⟩`. -/
theorem mmTensor_kronPow_isEquiv (F : Type*) [CommSemiring F] (a b c k : ℕ) :
    IsEquiv ((mmTensor F a b c).kronPow k) (mmTensor F (a ^ k) (b ^ k) (c ^ k)) := by
  obtain ⟨e, he⟩ := mmTensor_kronPi_sameMode F (α := Fin k) (fun _ => a) (fun _ => b) (fun _ => c)
  have hp : ∀ n : ℕ, (∏ _ : Fin k, n) = n ^ k := fun n => by simp
  let ePow : ∀ i : Fin 3, mmModes (a ^ k) (b ^ k) (c ^ k) i ≃
      mmModes (∏ _ : Fin k, a) (∏ _ : Fin k, b) (∏ _ : Fin k, c) i := fun i => match i with
    | 0 => Equiv.prodCongr (finCongr (hp a).symm) (finCongr (hp b).symm)
    | 1 => Equiv.prodCongr (finCongr (hp b).symm) (finCongr (hp c).symm)
    | 2 => Equiv.prodCongr (finCongr (hp c).symm) (finCongr (hp a).symm)
  refine ⟨Equiv.refl (Fin 3), fun i => (ePow i).trans (e i).symm, fun idx => ?_⟩
  have h := he idx
  change Tensor.kronPi (fun _ : Fin k => mmTensor F a b c) idx =
    mmTensor F (a ^ k) (b ^ k) (c ^ k) (fun i => ((ePow i).trans (e i).symm).symm (idx i))
  rw [h]
  simp only [mmTensor_apply]
  change (if (e 0 (idx 0)).2 = (e 1 (idx 1)).1 ∧ (e 1 (idx 1)).2 = (e 2 (idx 2)).1 ∧
        (e 2 (idx 2)).2 = (e 0 (idx 0)).1 then (1 : F) else 0) =
    if finCongr (hp b) (e 0 (idx 0)).2 = finCongr (hp b) (e 1 (idx 1)).1 ∧
       finCongr (hp c) (e 1 (idx 1)).2 = finCongr (hp c) (e 2 (idx 2)).1 ∧
       finCongr (hp a) (e 2 (idx 2)).2 = finCongr (hp a) (e 0 (idx 0)).1 then 1 else 0
  simp only [Equiv.apply_eq_iff_eq]

/-- Monotonicity of `mmTensor` under restriction: smaller dimensions restrict from larger ones. -/
theorem isRestriction_mmTensor_mono (F : Type*) [CommSemiring F]
    {a b c a' b' c' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    IsRestriction (mmTensor F a b c) (mmTensor F a' b' c') := by
  classical
  let inj : ∀ (i : Fin 3), mmModes a b c i → mmModes a' b' c' i := fun i => match i with
    | 0 => fun p => (Fin.castLE ha p.1, Fin.castLE hb p.2)
    | 1 => fun p => (Fin.castLE hb p.1, Fin.castLE hc p.2)
    | 2 => fun p => (Fin.castLE hc p.1, Fin.castLE ha p.2)
  let M : ∀ i : Fin 3, mmModes a' b' c' i → mmModes a b c i → F := fun i y x =>
    if y = inj i x then 1 else 0
  refine ⟨M, ?_⟩
  funext idx
  simp only [Tensor.restrict_apply]
  let u₀ : ∀ i : Fin 3, mmModes a' b' c' i := fun i => inj i (idx i)
  rw [Finset.sum_eq_single u₀]
  · have hprod : (∏ i : Fin 3, M i (u₀ i) (idx i)) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [M, u₀]
    rw [hprod, mul_one]
    simp only [mmTensor_apply, u₀, inj, Fin.castLE_inj]
  · intro u _ hne
    have hex : ∃ i : Fin 3, u i ≠ u₀ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    simp [M, u₀, hi]
  · intro h; exact absurd (Finset.mem_univ u₀) h

private theorem rectMatMulExp_set_nonempty (F : Type*) [CommSemiring F] {t : ℝ} (ht : 0 ≤ t) :
    {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (tensorRank (mmTensor F n (Nat.ceil ((n : ℝ) ^ t)) n) : ℝ) ≤ C * (n : ℝ) ^ β}.Nonempty := by
  classical
  refine ⟨2 + t, by positivity, 2, fun n hn => ?_⟩
  have h1 : tensorRank (mmTensor F n (Nat.ceil ((n : ℝ) ^ t)) n) ≤
      n * Nat.ceil ((n : ℝ) ^ t) * n := by
    have hr : HasRankLe (mmTensor F n (Nat.ceil ((n : ℝ) ^ t)) n)
        (n * Nat.ceil ((n : ℝ) ^ t) * n) := by
      let e : (Fin n × Fin (Nat.ceil ((n : ℝ) ^ t)) × Fin n) ≃
          Fin (n * Nat.ceil ((n : ℝ) ^ t) * n) :=
        ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr finProdFinEquiv (Equiv.refl _))).trans
          finProdFinEquiv
      refine ⟨fun _ => 1, fun r i => match i with
        | 0 => fun p => if p = ((e.symm r).1, (e.symm r).2.1) then 1 else 0
        | 1 => fun p => if p = ((e.symm r).2.1, (e.symm r).2.2) then 1 else 0
        | 2 => fun p => if p = ((e.symm r).2.2, (e.symm r).1) then 1 else 0, ?_⟩
      funext idx
      simp only [mmTensor_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul,
        Tensor.rankOne_apply, Fin.prod_univ_three]
      by_cases hc : (idx 0).2 = (idx 1).1 ∧ (idx 1).2 = (idx 2).1 ∧ (idx 2).2 = (idx 0).1
      · simp only [hc, and_self, ↓reduceIte]
        let r₀ := e ((idx 0).1, (idx 0).2, (idx 1).2)
        rw [Finset.sum_eq_single r₀]
        · have hs : e.symm r₀ = ((idx 0).1, (idx 0).2, (idx 1).2) := e.symm_apply_apply _
          rw [hs]
          have h0 : idx 0 = ((idx 0).1, (idx 0).2) := Prod.ext rfl rfl
          have h1 : idx 1 = ((idx 0).2, (idx 1).2) := Prod.ext hc.1.symm rfl
          have h2 : idx 2 = ((idx 1).2, (idx 0).1) := Prod.ext hc.2.1.symm hc.2.2
          have e0 : (if idx 0 = ((idx 0).1, (idx 0).2) then (1 : F) else 0) = 1 :=
            ite_eq_left_iff.mpr fun h => absurd h0 h
          have e1 : (if idx 1 = ((idx 0).2, (idx 1).2) then (1 : F) else 0) = 1 :=
            ite_eq_left_iff.mpr fun h => absurd h1 h
          have e2 : (if idx 2 = ((idx 1).2, (idx 0).1) then (1 : F) else 0) = 1 :=
            ite_eq_left_iff.mpr fun h => absurd h2 h
          rw [e0, e1, e2, mul_one, mul_one]
        · intro r _ hrne
          have hne : e.symm r ≠ ((idx 0).1, (idx 0).2, (idx 1).2) := fun h =>
            hrne (by rw [← e.apply_symm_apply r, h])
          split_ifs with h0 h1 h2
          · exfalso; apply hne
            have hp0 := congrArg Prod.fst h0
            have hp1 := congrArg Prod.snd h0
            have hp2 := congrArg Prod.snd h1
            exact Prod.ext hp0.symm (Prod.ext hp1.symm hp2.symm)
          all_goals simp
        · intro h; exact absurd (Finset.mem_univ r₀) h
      · simp only [hc, ↓reduceIte]
        refine (Finset.sum_eq_zero fun r _ => ?_).symm
        split_ifs with h0 h1 h2
        · exfalso; apply hc
          have h02 := congrArg Prod.snd h0
          have h11 := congrArg Prod.fst h1
          have h12 := congrArg Prod.snd h1
          have h21 := congrArg Prod.fst h2
          have h22 := congrArg Prod.snd h2
          have h01 := congrArg Prod.fst h0
          exact ⟨h02.trans h11.symm, h12.trans h21.symm, h22.trans h01.symm⟩
        all_goals simp
    exact tensorRank_le_of_hasRankLe hr
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnt1 : (1 : ℝ) ≤ (n : ℝ) ^ t := Real.one_le_rpow hn1 ht
  have hceil : (Nat.ceil ((n : ℝ) ^ t) : ℝ) ≤ 2 * (n : ℝ) ^ t := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ t)
    linarith
  have hr1 : (tensorRank (mmTensor F n (Nat.ceil ((n : ℝ) ^ t)) n) : ℝ) ≤
      (n : ℝ) * (Nat.ceil ((n : ℝ) ^ t) : ℝ) * (n : ℝ) := by exact_mod_cast h1
  have hpow : (n : ℝ) * (2 * (n : ℝ) ^ t) * (n : ℝ) = 2 * (n : ℝ) ^ (2 + t) := by
    rw [Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ)), Real.rpow_two]
    ring
  have hstep : (n : ℝ) * (Nat.ceil ((n : ℝ) ^ t) : ℝ) * (n : ℝ) ≤
      (n : ℝ) * (2 * (n : ℝ) ^ t) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hceil (by positivity)) (by positivity)
  calc (tensorRank (mmTensor F n (Nat.ceil ((n : ℝ) ^ t)) n) : ℝ)
      ≤ (n : ℝ) * (Nat.ceil ((n : ℝ) ^ t) : ℝ) * (n : ℝ) := hr1
    _ ≤ (n : ℝ) * (2 * (n : ℝ) ^ t) * (n : ℝ) := hstep
    _ = 2 * (n : ℝ) ^ (2 + t) := hpow

/-- The graph exponent of `rectTriangle r s` equals `s * rectMatMulExp F (r / s)` for every
`s ≥ 1`. -/
theorem graphExponent_rectTriangle (F : Type*) [CommSemiring F] {r s : ℕ} (hs : 1 ≤ s) :
    graphExponent F (rectTriangle r s) = (s : ℝ) * rectMatMulExp F ((r : ℝ) / (s : ℝ)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have ht_nn : (0 : ℝ) ≤ (r : ℝ) / (s : ℝ) := by positivity
  apply le_antisymm
  · -- `graphExponent F (rectTriangle r s) ≤ s * rectMatMulExp F (r / s)`
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hlt : rectMatMulExp F ((r : ℝ) / (s : ℝ)) <
        rectMatMulExp F ((r : ℝ) / (s : ℝ)) + ε / (s : ℝ) := by
      have : 0 < ε / (s : ℝ) := div_pos hε hs_pos; linarith
    obtain ⟨β, ⟨hβ0, C, hC⟩, hβlt⟩ :=
      exists_lt_of_csInf_lt (rectMatMulExp_set_nonempty F ht_nn) hlt
    have hmem : (s : ℝ) * β ∈ {γ : ℝ | 0 ≤ γ ∧ ∃ C' : ℝ, ∀ n : ℕ, 1 ≤ n →
        (tensorRank (graphTensor F (rectTriangle r s) n) : ℝ) ≤ C' * (n : ℝ) ^ γ} := by
      refine ⟨mul_nonneg hs_pos.le hβ0, C, fun n hn => ?_⟩
      have hEq := tensorRank_eq_of_isEquiv (graphTensor_rectTriangle_isEquiv_mmTensor F r s n)
      rw [hEq]
      have hns1 : 1 ≤ n ^ s := Nat.one_le_pow s n (by omega)
      have hceil_eq : Nat.ceil (((n ^ s : ℕ) : ℝ) ^ ((r : ℝ) / (s : ℝ))) = n ^ r := by
        have hpow : (((n ^ s : ℕ) : ℝ) ^ ((r : ℝ) / (s : ℝ))) = ((n ^ r : ℕ) : ℝ) := by
          push_cast
          rw [← Real.rpow_natCast (n : ℝ) s, ← Real.rpow_mul (Nat.cast_nonneg n),
            mul_div_cancel₀ _ hs_pos.ne', Real.rpow_natCast]
        rw [hpow, Nat.ceil_natCast]
      have hbd := hC (n ^ s) hns1
      rw [hceil_eq] at hbd
      have hpow2 : (((n ^ s : ℕ) : ℝ) ^ β) = (n : ℝ) ^ ((s : ℝ) * β) := by
        push_cast
        rw [← Real.rpow_natCast (n : ℝ) s, ← Real.rpow_mul (Nat.cast_nonneg n)]
      rwa [hpow2] at hbd
    have hle : graphExponent F (rectTriangle r s) ≤ (s : ℝ) * β :=
      csInf_le ⟨0, fun _ h => h.1⟩ hmem
    have hstep : (s : ℝ) * β < (s : ℝ) * (rectMatMulExp F ((r : ℝ) / (s : ℝ)) + ε / (s : ℝ)) :=
      mul_lt_mul_of_pos_left hβlt hs_pos
    have hsimp : (s : ℝ) * (rectMatMulExp F ((r : ℝ) / (s : ℝ)) + ε / (s : ℝ)) =
        (s : ℝ) * rectMatMulExp F ((r : ℝ) / (s : ℝ)) + ε := by
      field_simp [hs_pos.ne']
    linarith
  · -- `s * rectMatMulExp F (r / s) ≤ graphExponent F (rectTriangle r s)`
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hlt : graphExponent F (rectTriangle r s) < graphExponent F (rectTriangle r s) + ε := by
      linarith
    obtain ⟨γ, ⟨hγ0, C, hC⟩, hγlt⟩ :=
      exists_lt_of_csInf_lt (graphExponent_set_nonempty F (rectTriangle r s)) hlt
    have hmem : γ / (s : ℝ) ∈ {β : ℝ | 0 ≤ β ∧ ∃ C' : ℝ, ∀ n : ℕ, 1 ≤ n →
        (tensorRank (mmTensor F n (Nat.ceil ((n : ℝ) ^ ((r : ℝ) / (s : ℝ)))) n) : ℝ) ≤
          C' * (n : ℝ) ^ β} := by
      refine ⟨div_nonneg hγ0 hs_pos.le, max C 0 * (2 : ℝ) ^ γ, fun n hn => ?_⟩
      let N : ℕ := Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / (s : ℝ)))
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hroot1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (s : ℝ)) :=
        Real.one_le_rpow hn1 (by positivity)
      have hN_ge : (n : ℝ) ^ ((1 : ℝ) / (s : ℝ)) ≤ (N : ℝ) := Nat.le_ceil _
      have hN1 : 1 ≤ N := by
        have : (1 : ℝ) ≤ (N : ℝ) := hroot1.trans hN_ge
        exact_mod_cast this
      have hN_le : (N : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / (s : ℝ)) := by
        have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (s : ℝ)))
        linarith
      have hn_le_Ns : n ≤ N ^ s := by
        have h1 : (n : ℝ) ≤ (N : ℝ) ^ s := by
          calc (n : ℝ) = ((n : ℝ) ^ ((1 : ℝ) / (s : ℝ))) ^ s := by
                rw [← Real.rpow_natCast _ s, ← Real.rpow_mul hn_pos.le,
                  one_div_mul_cancel hs_pos.ne', Real.rpow_one]
            _ ≤ (N : ℝ) ^ s := pow_le_pow_left₀ (by positivity) hN_ge s
        exact_mod_cast h1
      have hceil_le_Nr : Nat.ceil ((n : ℝ) ^ ((r : ℝ) / (s : ℝ))) ≤ N ^ r := by
        refine Nat.ceil_le.mpr ?_
        have h1 : (n : ℝ) ^ ((r : ℝ) / (s : ℝ)) ≤ ((N ^ r : ℕ) : ℝ) := by
          push_cast
          calc (n : ℝ) ^ ((r : ℝ) / (s : ℝ))
              = ((n : ℝ) ^ ((1 : ℝ) / (s : ℝ))) ^ r := by
                rw [← Real.rpow_natCast _ r, ← Real.rpow_mul hn_pos.le,
                  one_div_mul_eq_div]
            _ ≤ (N : ℝ) ^ r := pow_le_pow_left₀ (by positivity) hN_ge r
        exact h1
      have hres : IsRestriction
          (mmTensor F n (Nat.ceil ((n : ℝ) ^ ((r : ℝ) / (s : ℝ)))) n)
          (mmTensor F (N ^ s) (N ^ r) (N ^ s)) :=
        isRestriction_mmTensor_mono F hn_le_Ns hceil_le_Nr hn_le_Ns
      have hrank1 : (tensorRank (mmTensor F n (Nat.ceil ((n : ℝ) ^ ((r : ℝ) / (s : ℝ)))) n) : ℝ) ≤
          (tensorRank (graphTensor F (rectTriangle r s) N) : ℝ) := by
        have hEq := tensorRank_eq_of_isEquiv (graphTensor_rectTriangle_isEquiv_mmTensor F r s N)
        rw [hEq]
        exact_mod_cast tensorRank_le_of_isRestriction hres
      have hrank2 : (tensorRank (graphTensor F (rectTriangle r s) N) : ℝ) ≤
          max C 0 * (N : ℝ) ^ γ :=
        (hC N hN1).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
      have hNpow : (N : ℝ) ^ γ ≤ (2 : ℝ) ^ γ * (n : ℝ) ^ (γ / (s : ℝ)) := by
        calc (N : ℝ) ^ γ
            ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / (s : ℝ))) ^ γ :=
              Real.rpow_le_rpow (by positivity) hN_le hγ0
          _ = (2 : ℝ) ^ γ * ((n : ℝ) ^ ((1 : ℝ) / (s : ℝ))) ^ γ :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = (2 : ℝ) ^ γ * (n : ℝ) ^ (γ / (s : ℝ)) := by
              rw [← Real.rpow_mul hn_pos.le, one_div_mul_eq_div]
      calc (tensorRank (mmTensor F n (Nat.ceil ((n : ℝ) ^ ((r : ℝ) / (s : ℝ)))) n) : ℝ)
          ≤ max C 0 * (N : ℝ) ^ γ := hrank1.trans hrank2
        _ ≤ max C 0 * ((2 : ℝ) ^ γ * (n : ℝ) ^ (γ / (s : ℝ))) :=
            mul_le_mul_of_nonneg_left hNpow (le_max_right C 0)
        _ = max C 0 * (2 : ℝ) ^ γ * (n : ℝ) ^ (γ / (s : ℝ)) := by ring
    have hle : rectMatMulExp F ((r : ℝ) / (s : ℝ)) ≤ γ / (s : ℝ) :=
      csInf_le ⟨0, fun _ h => h.1⟩ hmem
    have hmul : (s : ℝ) * rectMatMulExp F ((r : ℝ) / (s : ℝ)) ≤ γ := by
      have := mul_le_mul_of_nonneg_left hle hs_pos.le
      rwa [mul_div_cancel₀ _ hs_pos.ne'] at this
    linarith

/-- **Rectangular Schönhage Asymptotic Sum Inequality**: over every field `F`, if `p ≥ 1` copies
of `mmTensor F B A B` (with `B ≥ 2` and `B ^ r ≤ A ^ s`, `s ≥ 1`) have border rank at most `R`,
then `p * B ^ ω(r / s) ≤ R`. -/
theorem asymp_sum_ineq_mmTensor {F : Type*} [Field F] {r s p A B R : ℕ}
    (hs : 1 ≤ s) (hp : 1 ≤ p) (hB : 2 ≤ B) (hAB : B ^ r ≤ A ^ s)
    (hbr : HasBorderRankLe (Tensor.dsum fun _ : Fin p => mmTensor F B A B) R) :
    (p : ℝ) * (B : ℝ) ^ rectMatMulExp F ((r : ℝ) / (s : ℝ)) ≤ (R : ℝ) := by
  -- Take `s`-th Kronecker power to get `p^s` copies of `mmTensor F (B^s) (A^s) (B^s)`.
  have hbr_pow : HasBorderRankLe
      ((Tensor.dsum fun _ : Fin p => mmTensor F B A B).kronPow s) (R ^ s) := by
    have h := HasBorderRankLe.kronPi (α := Fin s) (fun _ => hbr)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hbr_diag : HasBorderRankLe
      (((Tensor.diag F (Fin 3) (Fin p)).kron (mmTensor F B A B)).kronPow s) (R ^ s) := by
    rwa [Tensor.dsum_const_eq_diag_kron] at hbr_pow
  -- `((diag p) ⊗ T)^{⊗ s} ≅ (diag (p^s)) ⊗ T^{⊗ s}`!
  have hEq_split : IsEquiv
      ((Tensor.diag F (Fin 3) (Fin (p ^ s))).kron ((mmTensor F B A B).kronPow s))
      (((Tensor.diag F (Fin 3) (Fin p)).kron (mmTensor F B A B)).kronPow s) := by
    let eP : (Fin s → Fin p) ≃ Fin (p ^ s) :=
      (Fintype.equivFin (Fin s → Fin p)).trans (finCongr (by simp))
    let fM : ∀ i : Fin 3,
        (Fin s → Fin p × mmModes B A B i) ≃ (Fin (p ^ s) × (Fin s → mmModes B A B i)) :=
      fun i => (Equiv.arrowProdEquivProdArrow _ _ _).trans
        (Equiv.prodCongr eP (Equiv.refl _))
    refine ⟨Equiv.refl (Fin 3), fM, fun idx => ?_⟩
    change ((Tensor.diag F (Fin 3) (Fin (p ^ s))).kron ((mmTensor F B A B).kronPow s)) idx =
      (((Tensor.diag F (Fin 3) (Fin p)).kron (mmTensor F B A B)).kronPow s)
        (fun i => (fM i).symm (idx i))
    simp only [Tensor.kron_apply, Tensor.kronPow_apply, Tensor.diag_apply, fM,
      Equiv.symm_trans_apply,
      Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
      Equiv.arrowProdEquivProdArrow_symm_apply]
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases hex : ∃ k : Fin (p ^ s), ∀ i : Fin 3, (idx i).1 = k
    · rcases hex with ⟨k, hk⟩
      have h1 : ∃ k' : Fin (p ^ s), ∀ i : Fin 3, (idx i).1 = k' := ⟨k, hk⟩
      simp only [h1, ↓reduceIte]
      refine (Finset.prod_eq_one fun t _ => ?_).symm
      have ht : ∃ k' : Fin p, ∀ i : Fin 3, eP.symm (idx i).1 t = k' :=
        ⟨eP.symm k t, fun i => by rw [hk i]⟩
      simp [ht]
    · simp only [hex, ↓reduceIte]
      have hne : ∃ i : Fin 3, (idx i).1 ≠ (idx 0).1 := by
        by_contra hall; push Not at hall
        exact hex ⟨(idx 0).1, hall⟩
      obtain ⟨i, hi⟩ := hne
      have ht : ∃ t : Fin s, eP.symm (idx i).1 t ≠ eP.symm (idx 0).1 t := by
        by_contra hall; push Not at hall
        exact hi (eP.symm.injective (funext hall))
      obtain ⟨t, ht⟩ := ht
      refine (Finset.prod_eq_zero (Finset.mem_univ t) ?_).symm
      have hnot : ¬ ∃ k' : Fin p, ∀ j : Fin 3, eP.symm (idx j).1 t = k' := by
        rintro ⟨k', hk'⟩; exact ht ((hk' i).trans (hk' 0).symm)
      simp [hnot]
  have hKronDiag : ∀ {X Y : Fin 3 → Type} {S : Tensor F X} {T : Tensor F Y},
      IsEquiv S T → IsEquiv ((Tensor.diag F (Fin 3) (Fin (p ^ s))).kron S)
        ((Tensor.diag F (Fin 3) (Fin (p ^ s))).kron T) := by
    intro X Y S T ⟨e, f, hf⟩
    refine ⟨e, fun j => Equiv.prodCongr (Equiv.refl (Fin (p ^ s))) (f j), fun idx => ?_⟩
    simp only [Tensor.kron_apply, Tensor.diag_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
      Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
    rw [hf (fun i => (idx i).2)]
    congr 1; congr 1
    exact propext ⟨fun ⟨k, hk⟩ => ⟨k, fun j => hk (e j)⟩,
      fun ⟨k, hk⟩ => ⟨k, fun i => by
        have hEq : (idx (e (e.symm i))).1 = (idx i).1 := by
          generalize h : e (e.symm i) = j
          have hj : j = i := h ▸ e.apply_symm_apply i
          subst hj; rfl
        exact hEq.symm.trans (hk (e.symm i))⟩⟩
  have hbr1 : HasBorderRankLe
      ((Tensor.diag F (Fin 3) (Fin (p ^ s))).kron (mmTensor F (B ^ s) (A ^ s) (B ^ s))) (R ^ s) :=
    (hbr_diag.of_isEquiv hEq_split).of_isEquiv
      (hKronDiag (mmTensor_kronPow_isEquiv F B A B s).symm)
  have hres : IsRestriction
      ((Tensor.diag F (Fin 3) (Fin (p ^ s))).kron (mmTensor F (B ^ s) (B ^ r) (B ^ s)))
      ((Tensor.diag F (Fin 3) (Fin (p ^ s))).kron (mmTensor F (B ^ s) (A ^ s) (B ^ s))) :=
    (IsRestriction.refl _).kron (isRestriction_mmTensor_mono F le_rfl hAB le_rfl)
  have hbr2 : HasBorderRankLe
      ((Tensor.diag F (Fin 3) (Fin (p ^ s))).kron (graphTensor F (rectTriangle r s) B)) (R ^ s) :=
    (hbr1.of_isRestriction hres).of_isEquiv
      (hKronDiag (graphTensor_rectTriangle_isEquiv_mmTensor F r s B))
  have : Nonempty (Fin (r + s + s)) := ⟨⟨0, by omega⟩⟩
  have hps1 : 1 ≤ p ^ s := Nat.one_le_pow s p (by omega)
  have hsum := asymp_sum_ineq_graphTensor (rectTriangle r s) hps1 hB
    (asympRank_le_of_hasBorderRankLe hbr2)
  rw [graphExponent_rectTriangle F hs] at hsum
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hpow_lhs : ((p : ℝ) * (B : ℝ) ^ rectMatMulExp F ((r : ℝ) / (s : ℝ))) ^ s =
      ((p ^ s : ℕ) : ℝ) * (B : ℝ) ^ ((s : ℝ) * rectMatMulExp F ((r : ℝ) / (s : ℝ))) := by
    rw [mul_pow, Nat.cast_pow]
    congr 1
    rw [← Real.rpow_natCast ((B : ℝ) ^ _) s, ← Real.rpow_mul hBpos.le, mul_comm]
  have hpow_le : ((p : ℝ) * (B : ℝ) ^ rectMatMulExp F ((r : ℝ) / (s : ℝ))) ^ s ≤ (R : ℝ) ^ s := by
    rw [hpow_lhs]
    simpa [Nat.cast_pow] using hsum
  exact le_of_pow_le_pow_left₀ (by omega : s ≠ 0) (Nat.cast_nonneg R) hpow_le

/-! ### Section 2: Zero-Penalty Integer-Gibbs 3-Mode Laser & Product Pigeonhole Lemma -/

/-- **Zero-penalty integer-Gibbs 3-mode Laser Method**: given any tight 3-mode support
`Φ ⊆ Fin 3 → B` and strictly positive integer Gibbs factors `a : Fin 3 → B → ℕ`, setting
`d₀ x = a 0 (x 0) * a 1 (x 1) * a 2 (x 2)` and `D = ∑ x : Φ, d₀ x` gives `M_ent = H(P₀)`
identically, so `exists_zeroOut_tight3_of_gibbs` achieves full marginal entropy
`min_j H(P_marg j) - ε` with zero KL-divergence loss. -/
theorem exists_zeroOut_tight3_of_intGibbs
    {B : Type*} [Fintype B] [DecidableEq B]
    {Φ : Finset (Fin 3 → B)} (hΦne : Φ.Nonempty)
    {α : Fin 3 → B → ℤ} (hα : IsTightOn Φ α)
    (a : Fin 3 → B → ℕ) (ha_pos : ∀ j b, 0 < a j b)
    {ε : ℝ} (hε : 0 < ε) :
    let d₀ : Φ → ℕ := fun x => a 0 (x.1 0) * a 1 (x.1 1) * a 2 (x.1 2)
    let D : ℕ := ∑ x : Φ, d₀ x
    let P_marg : Fin 3 → B → ℝ := fun j b =>
      ((∑ x : Φ with x.1 j = b, d₀ x : ℕ) : ℝ) / (D : ℝ)
    let μ_min : ℝ := min (shannonEntropy (P_marg 0))
      (min (shannonEntropy (P_marg 1)) (shannonEntropy (P_marg 2)))
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ U ⊆ typeClass (m * D) (fun x : Φ => m * d₀ x),
        (∀ j : Fin 3, Set.InjOn (fun u => coordWord u j) (U : Set (Fin (m * D) → Φ))) ∧
        (∀ v : Fin (m * D) → Φ,
          (∀ j : Fin 3, coordWord v j ∈ U.image (fun u => coordWord u j)) → v ∈ U) ∧
        (2 : ℝ) ^ (((m * D : ℕ) : ℝ) * (μ_min - ε)) ≤ (U.card : ℝ) := by
  intro d₀ D P_marg μ_min
  have hd₀_pos : ∀ x : Φ, 0 < d₀ x := fun x =>
    Nat.mul_pos (Nat.mul_pos (ha_pos 0 _) (ha_pos 1 _)) (ha_pos 2 _)
  have ⟨x₀, hx₀⟩ := hΦne
  have hD_pos : 0 < D :=
    lt_of_lt_of_le (hd₀_pos ⟨x₀, hx₀⟩)
      (Finset.single_le_sum (f := d₀) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (⟨x₀, hx₀⟩ : Φ)))
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  let u : Fin 3 → B → ℝ := fun j b =>
    if j = 0 then (a 0 b : ℝ) / (D : ℝ) else (a j b : ℝ)
  have hu_pos : ∀ j b, 0 < u j b := fun j b => by
    dsimp only [u]; split_ifs
    · exact div_pos (by exact_mod_cast ha_pos 0 b) hD_rpos
    · exact_mod_cast ha_pos j b
  have hu_prod : ∀ x : Φ, (∏ j : Fin 3, u j (x.1 j)) = (d₀ x : ℝ) / (D : ℝ) := fun x => by
    rw [Fin.prod_univ_three]
    dsimp only [u, d₀]
    simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]
    push_cast; ring
  have hu_sum : ∑ x : Φ, ∏ j : Fin 3, u j (x.1 j) ≤ 1 := by
    simp_rw [hu_prod]
    rw [← Finset.sum_div]
    have hsum : (∑ x : Φ, (d₀ x : ℝ)) = (D : ℝ) := by exact_mod_cast (rfl : ∑ x : Φ, d₀ x = D)
    rw [hsum, div_self hD_rpos.ne']
  obtain ⟨m₀, hm₀⟩ :=
    exists_zeroOut_tight3_of_gibbs hD_pos hΦne hα d₀ rfl u hu_pos hu_sum hε
  -- Show `M_ent = shannonEntropy P₀` identically!
  let P₀ : Φ → ℝ := fun x => (d₀ x : ℝ) / (D : ℝ)
  have hM_eq : (∑ j : Fin 3, ∑ b : B, -(P_marg j b * Real.logb 2 (u j b))) =
      shannonEntropy P₀ := by
    have hlog : ∀ x : Φ, Real.logb 2 (P₀ x) = ∑ j : Fin 3, Real.logb 2 (u j (x.1 j)) := fun x => by
      have hpx : P₀ x = ∏ j : Fin 3, u j (x.1 j) := (hu_prod x).symm
      rw [hpx, Fin.prod_univ_three, Fin.sum_univ_three,
        Real.logb_mul (mul_pos (hu_pos 0 _) (hu_pos 1 _)).ne' (hu_pos 2 _).ne',
        Real.logb_mul (hu_pos 0 _).ne' (hu_pos 1 _).ne']
    have hP₀_marg : ∀ j : Fin 3, ∀ b : B, (∑ x : Φ with x.1 j = b, P₀ x) = P_marg j b :=
      fun j b => by dsimp only [P₀, P_marg]; rw [← Finset.sum_div]; push_cast; rfl
    calc (∑ j : Fin 3, ∑ b : B, -(P_marg j b * Real.logb 2 (u j b)))
        = ∑ j : Fin 3, ∑ b : B, ∑ x : Φ with x.1 j = b, -(P₀ x * Real.logb 2 (u j (x.1 j))) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
          rw [← hP₀_marg j b, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [(Finset.mem_filter.mp hx).2]
      _ = ∑ j : Fin 3, ∑ x : Φ, -(P₀ x * Real.logb 2 (u j (x.1 j))) := by
          refine Finset.sum_congr rfl fun j _ =>
            Finset.sum_fiberwise_of_maps_to (g := fun x : Φ => x.1 j)
              (fun x _ => Finset.mem_univ _) (fun x => -(P₀ x * Real.logb 2 (u j (x.1 j))))
      _ = ∑ x : Φ, ∑ j : Fin 3, -(P₀ x * Real.logb 2 (u j (x.1 j))) := Finset.sum_comm
      _ = ∑ x : Φ, -(P₀ x * Real.logb 2 (P₀ x)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hlog x, Finset.mul_sum, ← Finset.sum_neg_distrib]
      _ = shannonEntropy P₀ := (shannonEntropy_eq_sum P₀).symm
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨U, h1, h2, h3, h4⟩ := hm₀ m hm
  refine ⟨U, h1, h2, h3, ?_⟩
  have hsimp : μ_min - 2 * ((∑ j : Fin 3, ∑ b : B, -(P_marg j b * Real.logb 2 (u j b))) -
      shannonEntropy P₀) - ε = μ_min - ε := by
    rw [hM_eq]; ring
  simpa only [P₀, P_marg, μ_min, hsimp] using h4

/-- Given a family of `L` 3-mode tensors `T : ∀ r : Fin L, Tensor F (X r)` with block partitions
`blk r j : X r j → B r` supported on `Φ r`, and a fixed component pattern `pat : Fin n → Fin L`,
any injective, coordinate-closed subset `U` of compatible block-words `Fin n → (Σ r, Φ r)` with
pattern `pat` yields a direct-sum restriction of `Tensor.kronPi (fun t => T (pat t))`. -/
theorem blockZeroOut_fixedPat_isRestriction {F : Type*} [CommSemiring F]
    {L n : ℕ} {X : Fin L → Fin 3 → Type*} [∀ r j, Fintype (X r j)]
    {B : Fin L → Type*} [∀ r, DecidableEq (B r)]
    {Φ : ∀ r : Fin L, Finset (Fin 3 → B r)}
    (T : ∀ r : Fin L, Tensor F (X r))
    (blk : ∀ (r : Fin L) (j : Fin 3), X r j → B r)
    (hsupp : ∀ (r : Fin L) (x : ∀ j, X r j), T r x ≠ 0 → (fun j => blk r j (x j)) ∈ Φ r)
    (pat : Fin n → Fin L)
    (U : Finset (Fin n → (Σ r : Fin L, Φ r)))
    (hUpat : ∀ u ∈ U, ∀ t : Fin n, (u t).1 = pat t)
    (hU_inj : ∀ j : Fin 3, Set.InjOn (fun u (t : Fin n) =>
        (⟨(u t).1, (u t).2.1 j⟩ : Σ r : Fin L, B r)) (U : Set (Fin n → (Σ r : Fin L, Φ r))))
    (hU_closed : ∀ v : Fin n → (Σ r : Fin L, Φ r),
      (∀ j : Fin 3, (fun t : Fin n => (⟨(v t).1, (v t).2.1 j⟩ : Σ r : Fin L, B r)) ∈
        U.image (fun u (t : Fin n) => (⟨(u t).1, (u t).2.1 j⟩ : Σ r : Fin L, B r))) → v ∈ U) :
    IsRestriction
      (Tensor.dsumSigma fun u : U =>
        Tensor.kronPi fun t : Fin n =>
          (fun x : ∀ j : Fin 3, {a : X (pat t) j // blk (pat t) j a =
              cast (congrArg B (hUpat u.1 u.2 t)) ((u.1 t).2.1 j)} =>
            T (pat t) (fun j => (x j).1)))
      (Tensor.kronPi fun t : Fin n => T (pat t)) := by
  classical
  let cw : (Fin n → (Σ r : Fin L, Φ r)) → Fin 3 → (Fin n → Σ r : Fin L, B r) :=
    fun u j t => ⟨(u t).1, (u t).2.1 j⟩
  -- Target mode space of `dsumSigma` at mode `j`.
  let Y : U → Fin 3 → Type _ := fun u j =>
    ∀ t : Fin n, {a : X (pat t) j // blk (pat t) j a =
      cast (congrArg B (hUpat u.1 u.2 t)) ((u.1 t).2.1 j)}
  let M : ∀ j : Fin 3, (∀ t : Fin n, X (pat t) j) → (Σ u : U, Y u j) → F :=
    fun j f p => if ∀ t : Fin n, f t = (p.2 t).1 then 1 else 0
  refine ⟨M, ?_⟩
  funext idx
  simp only [Tensor.restrict_apply]
  let f₀ : ∀ j : Fin 3, ∀ t : Fin n, X (pat t) j := fun j t => ((idx j).2 t).1
  rw [Finset.sum_eq_single f₀]
  · have hprod1 : (∏ j : Fin 3, M j (f₀ j) (idx j)) = 1 :=
      Finset.prod_eq_one fun j _ => by simp [M, f₀]
    rw [hprod1, mul_one]
    by_cases hsame : ∀ j : Fin 3, (idx j).1 = (idx 0).1
    · have hidx_eq : idx = fun j =>
          ⟨(idx 0).1, cast (congrArg (fun u : U => Y u j) (hsame j)) (idx j).2⟩ := by
        funext j; exact Sigma.ext (hsame j) (cast_heq _ _).symm
      conv_lhs => rw [hidx_eq]
      rw [Tensor.dsumSigma_apply_same]
      simp only [Tensor.kronPi_apply]
      refine Finset.prod_congr rfl fun t _ => ?_
      congr 1; funext j
      have hcast_val : ∀ (u₁ u₂ : U) (hu : u₁ = u₂) (y : Y u₁ j),
          ((cast (congrArg (fun u : U => Y u j) hu) y) t).1 = (y t).1 := by
        rintro u _ rfl y; rfl
      exact hcast_val (idx j).1 (idx 0).1 (hsame j) (idx j).2
    · push Not at hsame
      obtain ⟨j₀, hj₀⟩ := hsame
      rw [Tensor.dsumSigma_apply_ne _ idx j₀ 0 hj₀]
      -- If `kronPi (T ∘ pat) f₀ ≠ 0`, each factor `T (pat t) (fun j => f₀ j t) ≠ 0`, so the
      -- block-word `v t` belongs to `Φ (pat t)` and matches `cw (idx j).1 j` on each mode `j`!
      by_contra hne0
      have hfac_ne : ∀ t : Fin n, T (pat t) (fun j => f₀ j t) ≠ 0 := fun t ht =>
        hne0 (Finset.prod_eq_zero (Finset.mem_univ t) ht).symm
      let v : Fin n → (Σ r : Fin L, Φ r) := fun t =>
        ⟨pat t, ⟨fun j => blk (pat t) j (f₀ j t), hsupp (pat t) _ (hfac_ne t)⟩⟩
      have hcw_eq : ∀ j : Fin 3, cw v j = cw (idx j).1.1 j := fun j => by
        funext t
        have hbt := ((idx j).2 t).2
        have hp := hUpat (idx j).1.1 (idx j).1.2 t
        dsimp only [cw, v, f₀]
        exact Sigma.ext hp.symm (by rw [hbt]; exact cast_heq _ _)
      have hv_mem : v ∈ U := hU_closed v fun j =>
        Finset.mem_image.mpr ⟨(idx j).1.1, (idx j).1.2, (hcw_eq j).symm⟩
      have heq_j₀ : (idx j₀).1.1 = v := hU_inj j₀ (idx j₀).1.2 hv_mem (hcw_eq j₀).symm
      have heq_0 : (idx 0).1.1 = v := hU_inj 0 (idx 0).1.2 hv_mem (hcw_eq 0).symm
      exact hj₀ (Subtype.ext (heq_j₀.trans heq_0.symm))
  · intro f _ hfne
    have hex : ∃ j : Fin 3, f j ≠ f₀ j := by
      by_contra hall; push Not at hall; exact hfne (funext hall)
    obtain ⟨j, hj⟩ := hex
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
    have hnot : ¬ ∀ t : Fin n, f j t = ((idx j).2 t).1 := fun hall => hj (funext hall)
    simp [M, hnot]
  · intro h; exact absurd (Finset.mem_univ f₀) h

/-- **Product 3-mode integer-Gibbs Laser Lemma** (pigeonhole on the direct-sum alphabet):
given `L ≥ 1` tight 3-mode supports `Φ r ⊆ Fin 3 → B r`, positive counts `c r`, and positive
integer Gibbs factors `a r : Fin 3 → B r → ℕ`, letting
`d r x = a r 0 (x 0) * a r 1 (x 1) * a r 2 (x 2)`, `D r = ∑ x, d r x`, and
`D_tot = ∑ r, c r * D r`, for every `ε > 0` and sufficiently large `m`, there exist a fixed
component pattern `pat : Fin (m * D_tot) → Fin L` with `empCount pat r = m * c r * D r` and an
injective, coordinate-closed set `U` of compatible block-words of exact counts `m * c r * d r x`
with `|U| ≥ 2 ^ ((m * D_tot) * (min_j (∑ r, (c r * D r / D_tot) * H(P_{r, j})) - ε))`. -/
theorem exists_zeroOut_tight3_prod_of_intGibbs {L : ℕ} (hL : 1 ≤ L)
    {B : Fin L → Type*} [∀ r, Fintype (B r)] [∀ r, DecidableEq (B r)]
    {Φ : ∀ r : Fin L, Finset (Fin 3 → B r)} (hΦne : ∀ r, (Φ r).Nonempty)
    {α : ∀ r : Fin L, Fin 3 → B r → ℤ} (hα : ∀ r, IsTightOn (Φ r) (α r))
    (c : Fin L → ℕ) (hc_pos : ∀ r, 0 < c r)
    (a : ∀ r : Fin L, Fin 3 → B r → ℕ) (ha_pos : ∀ r j b, 0 < a r j b)
    {ε : ℝ} (hε : 0 < ε) :
    let d : ∀ r : Fin L, Φ r → ℕ := fun r x => a r 0 (x.1 0) * a r 1 (x.1 1) * a r 2 (x.1 2)
    let D : Fin L → ℕ := fun r => ∑ x : Φ r, d r x
    let D_tot : ℕ := ∑ r : Fin L, c r * D r
    let P_marg : ∀ r : Fin L, Fin 3 → B r → ℝ := fun r j b =>
      ((∑ x : Φ r with x.1 j = b, d r x : ℕ) : ℝ) / (D r : ℝ)
    let H_j : Fin 3 → ℝ := fun j =>
      ∑ r : Fin L, ((c r * D r : ℕ) : ℝ) / (D_tot : ℝ) * shannonEntropy (P_marg r j)
    let μ_min : ℝ := min (H_j 0) (min (H_j 1) (H_j 2))
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ (pat : Fin (m * D_tot) → Fin L),
        empCount pat = (fun r => m * (c r * D r)) ∧
        ∃ (U : Finset (Fin (m * D_tot) → (Σ r : Fin L, Φ r))),
          (∀ u ∈ U, ∀ t : Fin (m * D_tot), (u t).1 = pat t) ∧
          (∀ u ∈ U, ∀ r : Fin L, ∀ x : Φ r,
            (Finset.univ.filter fun t : Fin (m * D_tot) => u t = ⟨r, x⟩).card = m * (c r * d r x)) ∧
          (∀ j : Fin 3, Set.InjOn (fun u (t : Fin (m * D_tot)) =>
              (⟨(u t).1, (u t).2.1 j⟩ : Σ r : Fin L, B r))
            (U : Set (Fin (m * D_tot) → (Σ r : Fin L, Φ r)))) ∧
          (∀ v : Fin (m * D_tot) → (Σ r : Fin L, Φ r),
            (∀ j : Fin 3, (fun t => (⟨(v t).1, (v t).2.1 j⟩ : Σ r : Fin L, B r)) ∈
              U.image (fun u t => (⟨(u t).1, (u t).2.1 j⟩ : Σ r : Fin L, B r))) → v ∈ U) ∧
          (2 : ℝ) ^ (((m * D_tot : ℕ) : ℝ) * (μ_min - ε)) ≤ (U.card : ℝ) := by
  classical
  intro d D D_tot P_marg H_j μ_min
  have hd_pos : ∀ r (x : Φ r), 0 < d r x := fun r x =>
    Nat.mul_pos (Nat.mul_pos (ha_pos r 0 _) (ha_pos r 1 _)) (ha_pos r 2 _)
  have hD_pos : ∀ r : Fin L, 0 < D r := fun r => by
    obtain ⟨x₀, hx₀⟩ := hΦne r
    exact lt_of_lt_of_le (hd_pos r ⟨x₀, hx₀⟩)
      (Finset.single_le_sum (f := d r) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (⟨x₀, hx₀⟩ : Φ r)))
  let r₀ : Fin L := ⟨0, by omega⟩
  have hDtot_pos : 0 < D_tot :=
    lt_of_lt_of_le (Nat.mul_pos (hc_pos r₀) (hD_pos r₀))
      (Finset.single_le_sum (f := fun r => c r * D r) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ r₀))
  -- Direct-sum alphabet `B_big = Σ r, B r` and embedded support `Φ_big ⊆ Fin 3 → B_big`.
  let B_big := Σ r : Fin L, B r
  let emb : (Σ r : Fin L, Φ r) → (Fin 3 → B_big) := fun p j => ⟨p.1, p.2.1 j⟩
  have hemb_inj : Function.Injective emb := fun p₁ p₂ h => by
    have hr : p₁.1 = p₂.1 := congrArg (fun q : B_big => q.1) (congrFun h 0)
    rcases p₁ with ⟨r₁, x₁⟩; rcases p₂ with ⟨r₂, x₂⟩
    dsimp only at hr; subst hr
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun j => ?_)))
    have h2 : (⟨r₁, x₁.1 j⟩ : B_big) = ⟨r₁, x₂.1 j⟩ := congrFun h j
    exact eq_of_heq (Sigma.mk.inj h2).2
  let Φ_big : Finset (Fin 3 → B_big) := Finset.univ.image emb
  let eΦ : (Σ r : Fin L, Φ r) ≃ Φ_big :=
    { toFun := fun p => ⟨emb p, Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩⟩
      invFun := fun y => (Finset.mem_image.mp y.2).choose
      left_inv := fun p => hemb_inj (Finset.mem_image.mp
        (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩ : emb p ∈ Φ_big)).choose_spec.2
      right_inv := fun y => Subtype.ext (Finset.mem_image.mp y.2).choose_spec.2 }
  obtain ⟨x₀, hx₀⟩ := hΦne r₀
  have hΦbig_ne : Φ_big.Nonempty :=
    ⟨emb ⟨r₀, ⟨x₀, hx₀⟩⟩, Finset.mem_image.mpr ⟨⟨r₀, ⟨x₀, hx₀⟩⟩, Finset.mem_univ _, rfl⟩⟩
  -- Shifted tightness map `α_big` on `Φ_big`: pick `K > 2 * max |α r j b|`.
  let K : ℤ := (Finset.univ.sup fun p : (Σ r : Fin L, Fin 3 × B r) =>
    (α p.1 p.2.1 p.2.2).natAbs : ℕ) + 1
  have hK_pos : 0 < K := by positivity
  have hα_lt : ∀ r j b, |α r j b| < K := fun r j b => by
    have hle : (α r j b).natAbs ≤
        Finset.univ.sup (fun p : (Σ r : Fin L, Fin 3 × B r) => (α p.1 p.2.1 p.2.2).natAbs) :=
      Finset.le_sup (f := fun p : (Σ r : Fin L, Fin 3 × B r) => (α p.1 p.2.1 p.2.2).natAbs)
        (Finset.mem_univ ⟨r, (j, b)⟩)
    have habs : |α r j b| = ((α r j b).natAbs : ℤ) := Int.abs_eq_natAbs _
    rw [habs]; dsimp only [K]; omega
  let shift : Fin 3 → ℤ := ![1, 1, -2]
  let α_big : Fin 3 → B_big → ℤ := fun j p => shift j * (4 * K * (p.1.1 : ℤ)) + α p.1 j p.2
  have hα_big : IsTightOn Φ_big α_big := by
    refine ⟨fun j => ?_, fun v hv => ?_⟩
    · intro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ hEq
      dsimp only [α_big] at hEq
      have h1 := hα_lt r₁ j b₁
      have h2 := hα_lt r₂ j b₂
      have hs_ne : |shift j| = 1 ∨ |shift j| = 2 := by fin_cases j <;> decide
      have hr_eq : r₁ = r₂ := by
        apply Fin.ext
        by_contra hne
        have hdiff : 1 ≤ |(r₁.1 : ℤ) - (r₂.1 : ℤ)| :=
          Int.one_le_abs (sub_ne_zero.mpr (by omega))
        have hmul : 4 * K ≤ |shift j * (4 * K * (r₁.1 : ℤ)) - shift j * (4 * K * (r₂.1 : ℤ))| := by
          have hfac : shift j * (4 * K * (r₁.1 : ℤ)) - shift j * (4 * K * (r₂.1 : ℤ)) =
              shift j * (4 * K) * ((r₁.1 : ℤ) - (r₂.1 : ℤ)) := by ring
          rw [hfac, abs_mul, abs_mul, abs_of_pos (by omega : 0 < 4 * K)]
          rcases hs_ne with h1' | h2'
          · rw [h1', one_mul]
            nlinarith
          · rw [h2']
            nlinarith
        have hsub : shift j * (4 * K * (r₁.1 : ℤ)) - shift j * (4 * K * (r₂.1 : ℤ)) =
            α r₂ j b₂ - α r₁ j b₁ := by linarith
        rw [hsub] at hmul
        have htri : |α r₂ j b₂ - α r₁ j b₁| ≤ |α r₂ j b₂| + |α r₁ j b₁| := abs_sub _ _
        linarith
      subst hr_eq
      have hα_eq : α r₁ j b₁ = α r₁ j b₂ := by linarith
      exact Sigma.ext rfl (heq_of_eq ((hα r₁).1 j hα_eq))
    · obtain ⟨⟨r, x⟩, _, rfl⟩ := Finset.mem_image.mp hv
      rw [Fin.sum_univ_three]
      have hsum_r := (hα r).2 x.1 x.2
      rw [Fin.sum_univ_three] at hsum_r
      dsimp only [α_big, emb, shift, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
  -- Integer Gibbs factors on `Φ_big`: absorb `c r` into mode `0`!
  let a_big : Fin 3 → B_big → ℕ := fun j p =>
    if j = 0 then c p.1 * a p.1 0 p.2 else a p.1 j p.2
  have ha_big_pos : ∀ j p, 0 < a_big j p := fun j ⟨r, b⟩ => by
    dsimp only [a_big]; split_ifs
    · exact Nat.mul_pos (hc_pos r) (ha_pos r 0 b)
    · exact ha_pos r j b
  let d_big : Φ_big → ℕ := fun y => a_big 0 (y.1 0) * a_big 1 (y.1 1) * a_big 2 (y.1 2)
  have hd_big_eval : ∀ p : Σ r : Fin L, Φ r, d_big (eΦ p) = c p.1 * d p.1 p.2 := fun ⟨r, x⟩ => by
    dsimp only [d_big, eΦ, Equiv.coe_fn_mk, emb, a_big, d]
    simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]
    ring
  have hD_big_eq : (∑ y : Φ_big, d_big y) = D_tot := by
    rw [← Equiv.sum_comp eΦ]
    simp_rw [hd_big_eval]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => by dsimp only; rw [← Finset.mul_sum]
  -- Marginal distributions on `B_big`: `P_big j ⟨r, b⟩ = w r * P_marg r j b`, so
  -- `shannonEntropy (P_big j) = shannonEntropy w + H_j j`!
  let w : Fin L → ℝ := fun r => ((c r * D r : ℕ) : ℝ) / (D_tot : ℝ)
  have hw_pos : ∀ r : Fin L, 0 < w r := fun r =>
    div_pos (by exact_mod_cast Nat.mul_pos (hc_pos r) (hD_pos r)) (by exact_mod_cast hDtot_pos)
  have hw_sum : ∑ r : Fin L, w r = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    have : (∑ r : Fin L, ((c r * D r : ℕ) : ℝ)) = (D_tot : ℝ) := by exact_mod_cast rfl
    rw [this, div_self (by positivity)]
  let P_big_marg : Fin 3 → B_big → ℝ := fun j p =>
    ((∑ y : Φ_big with y.1 j = p, d_big y : ℕ) : ℝ) / ((∑ y : Φ_big, d_big y : ℕ) : ℝ)
  have hP_big_eval : ∀ j : Fin 3, ∀ r : Fin L, ∀ b : B r,
      P_big_marg j ⟨r, b⟩ = w r * P_marg r j b := fun j r b => by
    dsimp only [P_big_marg, w, P_marg]
    rw [hD_big_eq]
    have hnum : (∑ y : Φ_big with y.1 j = ⟨r, b⟩, d_big y) =
        c r * ∑ x : Φ r with x.1 j = b, d r x := by
      rw [Finset.sum_filter, ← Equiv.sum_comp eΦ]
      simp_rw [hd_big_eval]
      rw [Fintype.sum_sigma, Finset.sum_eq_single r]
      · rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : (eΦ ⟨r, x⟩).1 j = (⟨r, b⟩ : B_big) ↔ x.1 j = b :=
          ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, fun h => by
            change (⟨r, x.1 j⟩ : B_big) = ⟨r, b⟩; rw [h]⟩
        by_cases hx : x.1 j = b
        · simp [hiff.mpr hx, hx]
        · simp [show (eΦ ⟨r, x⟩).1 j ≠ (⟨r, b⟩ : B_big) from fun h => hx (hiff.mp h), hx]
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : (eΦ ⟨r', x⟩).1 j ≠ (⟨r, b⟩ : B_big) := fun h => hr' (congrArg Sigma.fst h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ r) h
    rw [hnum]
    have hDr_ne : (D r : ℝ) ≠ 0 := by exact_mod_cast (hD_pos r).ne'
    have hDtot_ne : (D_tot : ℝ) ≠ 0 := by exact_mod_cast hDtot_pos.ne'
    push_cast
    field_simp [hDr_ne, hDtot_ne]
  have hH_big_eq : ∀ j : Fin 3,
      shannonEntropy (P_big_marg j) = shannonEntropy w + H_j j := fun j => by
    dsimp only [H_j]
    rw [shannonEntropy_eq_sum, shannonEntropy_eq_sum]
    simp_rw [shannonEntropy_eq_sum]
    rw [Fintype.sum_sigma]
    have hterm : ∀ r : Fin L,
        (∑ b : B r, -(P_big_marg j ⟨r, b⟩ * Real.logb 2 (P_big_marg j ⟨r, b⟩))) =
        -(w r * Real.logb 2 (w r)) +
          w r * (∑ b : B r, -(P_marg r j b * Real.logb 2 (P_marg r j b))) := fun r => by
      have hwr : w r ≠ 0 := (hw_pos r).ne'
      have hPm_sum : ∑ b : B r, P_marg r j b = 1 := by
        dsimp only [P_marg]
        rw [← Finset.sum_div]
        have hfib : (∑ b : B r, ∑ x : Φ r with x.1 j = b, d r x) = D r :=
          Finset.sum_fiberwise_of_maps_to (g := fun x : Φ r => x.1 j)
            (fun x _ => Finset.mem_univ _) (d r)
        have hcast : (∑ b : B r, ((∑ x : Φ r with x.1 j = b, d r x : ℕ) : ℝ)) = (D r : ℝ) := by
          exact_mod_cast hfib
        rw [hcast, div_self (by exact_mod_cast (hD_pos r).ne')]
      have hsplit : ∀ b : B r,
          -(P_big_marg j ⟨r, b⟩ * Real.logb 2 (P_big_marg j ⟨r, b⟩)) =
          -(w r * Real.logb 2 (w r)) * P_marg r j b +
            w r * -(P_marg r j b * Real.logb 2 (P_marg r j b)) := by
        intro b
        rw [hP_big_eval j r b]
        by_cases hpb : P_marg r j b = 0
        · simp [hpb]
        · rw [Real.logb_mul hwr hpb]; ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hPm_sum, mul_one, ← Finset.mul_sum]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
  obtain ⟨m₀, hm₀⟩ := exists_zeroOut_tight3_of_intGibbs hΦbig_ne hα_big a_big ha_big_pos hε
  refine ⟨max 1 m₀, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := (le_max_left 1 m₀).trans hm
  have hm0 : m₀ ≤ m := (le_max_right 1 m₀).trans hm
  obtain ⟨U_big, hU_sub, hU_inj, hU_closed, hU_card⟩ := hm₀ m hm0
  -- Transport `U_big` along `finCongr` (`m * ∑ d_big = m * D_tot`) and `eΦ.symm`!
  let N := m * D_tot
  let eFin : Fin (m * ∑ y : Φ_big, d_big y) ≃ Fin N :=
    finCongr (congrArg (m * ·) hD_big_eq)
  let toSig : (Fin (m * ∑ y : Φ_big, d_big y) → Φ_big) ≃ (Fin N → (Σ r : Fin L, Φ r)) :=
    Equiv.arrowCongr eFin eΦ.symm
  let U_all : Finset (Fin N → (Σ r : Fin L, Φ r)) := U_big.image toSig
  have hUall_card : U_all.card = U_big.card :=
    Finset.card_image_of_injective U_big toSig.injective
  let patOf : (Fin N → (Σ r : Fin L, Φ r)) → (Fin N → Fin L) := fun u t => (u t).1
  let cPat : Fin L → ℕ := fun r => m * (c r * D r)
  have hUall_cnt : ∀ u ∈ U_all, ∀ r : Fin L, ∀ x : Φ r,
      (Finset.univ.filter fun t : Fin N => u t = ⟨r, x⟩).card = m * (c r * d r x) := by
    intro u hu r x
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
    have htc := mem_typeClass.mp (hU_sub hu₀)
    have hc_y : empCount u₀ (eΦ ⟨r, x⟩) = m * d_big (eΦ ⟨r, x⟩) := congrFun htc (eΦ ⟨r, x⟩)
    rw [hd_big_eval ⟨r, x⟩] at hc_y
    rw [← hc_y]
    refine Finset.card_bij (fun t _ => eFin.symm t) (fun t ht => ?_)
      (fun t₁ _ t₂ _ h => eFin.symm.injective h) (fun t' ht' => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, toSig, Equiv.arrowCongr_apply,
        Function.comp_apply] at ht ⊢
      rw [← ht, Equiv.apply_symm_apply]
    · refine ⟨eFin t', ?_, eFin.symm_apply_apply t'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, toSig, Equiv.arrowCongr_apply,
        Function.comp_apply, Equiv.symm_apply_apply] at ht' ⊢
      rw [ht', Equiv.symm_apply_apply]
  have hpat_mem : ∀ u ∈ U_all, patOf u ∈ typeClass N cPat := by
    intro u hu
    rw [mem_typeClass]
    funext r
    have hpart : (Finset.univ.filter fun t : Fin N => (u t).1 = r) =
        Finset.univ.biUnion fun x : Φ r => Finset.univ.filter fun t : Fin N => u t = ⟨r, x⟩ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h; exact ⟨h ▸ (u t).2, Sigma.ext h (by cases h; rfl)⟩
      · rintro ⟨x, hx⟩; exact congrArg Sigma.fst hx
    rw [empCount_eq_card_filter, hpart, Finset.card_biUnion]
    · simp_rw [hUall_cnt u hu r]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    · intro x₁ _ x₂ _ hne
      exact Finset.disjoint_filter.mpr fun t _ h1 h2 =>
        hne (by
          have hEq : (⟨r, x₁⟩ : Σ r' : Fin L, Φ r') = ⟨r, x₂⟩ := h1.symm.trans h2
          exact eq_of_heq (Sigma.mk.inj hEq).2)
  -- Pigeonhole over `typeClass N cPat`!
  have hN_pos : 0 < N := Nat.mul_pos (by omega) hDtot_pos
  have hcPat_sum : ∑ r : Fin L, cPat r = N := by
    dsimp only [cPat, N]
    rw [← Finset.mul_sum]
  have hTC_card := card_typeClass_le_two_pow_entropy hN_pos hcPat_sum
  have hTC_ent : shannonEntropy (fun r : Fin L => (cPat r : ℝ) / (N : ℝ)) = shannonEntropy w := by
    congr 1; funext r
    dsimp only [cPat, N, w]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hm_ne]
  rw [hTC_ent] at hTC_card
  have hTC_ne : (typeClass N cPat).Nonempty := by
    have hUpos : 0 < U_all.card := by
      rw [hUall_card]
      by_contra h0
      have hc0 : U_big.card = 0 := by omega
      rw [hc0, Nat.cast_zero] at hU_card
      exact absurd hU_card (not_le.mpr (Real.rpow_pos_of_pos (by norm_num) _))
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hUpos
    exact ⟨patOf u, hpat_mem u hu⟩
  obtain ⟨pat₀, hpat₀_mem, hpat₀_max⟩ :=
    Finset.exists_max_image (typeClass N cPat)
      (fun pat => (U_all.filter fun u => patOf u = pat).card) hTC_ne
  let U := U_all.filter fun u => patOf u = pat₀
  have hcard_sum : U_all.card =
      ∑ pat ∈ typeClass N cPat, (U_all.filter fun u => patOf u = pat).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext u
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hu => ⟨patOf u, hpat_mem u hu, hu, rfl⟩, fun ⟨_, _, hu, _⟩ => hu⟩
    · intro p₁ _ p₂ _ hne
      exact Finset.disjoint_filter.mpr fun u _ h1 h2 => hne (h1.symm.trans h2)
  have hcard_mul : U_all.card ≤ (typeClass N cPat).card * U.card := by
    rw [hcard_sum]
    calc (∑ pat ∈ typeClass N cPat, (U_all.filter fun u => patOf u = pat).card)
        ≤ ∑ _pat ∈ typeClass N cPat, U.card := Finset.sum_le_sum fun pat hp => hpat₀_max pat hp
      _ = (typeClass N cPat).card * U.card := by rw [Finset.sum_const, smul_eq_mul]
  have hμ_big : min (shannonEntropy (P_big_marg 0))
        (min (shannonEntropy (P_big_marg 1)) (shannonEntropy (P_big_marg 2))) =
      shannonEntropy w + μ_min := by
    rw [hH_big_eq 0, hH_big_eq 1, hH_big_eq 2]
    dsimp only [μ_min]
    rw [add_min, add_min]
  have hU_lb : (2 : ℝ) ^ ((N : ℝ) * (μ_min - ε)) ≤ (U.card : ℝ) := by
    have hmul_r : (U_all.card : ℝ) ≤ ((typeClass N cPat).card : ℝ) * (U.card : ℝ) := by
      exact_mod_cast hcard_mul
    have h1 : (2 : ℝ) ^ ((N : ℝ) * (shannonEntropy w + μ_min - ε)) ≤ (U_all.card : ℝ) := by
      rw [hUall_card]
      have hNeq : m * ∑ y : Φ_big, d_big y = N := congrArg (m * ·) hD_big_eq
      calc (2 : ℝ) ^ ((N : ℝ) * (shannonEntropy w + μ_min - ε))
          = (2 : ℝ) ^ (((m * ∑ y : Φ_big, d_big y : ℕ) : ℝ) *
              (min (shannonEntropy (P_big_marg 0))
                (min (shannonEntropy (P_big_marg 1)) (shannonEntropy (P_big_marg 2))) - ε)) := by
            rw [hNeq, hμ_big]
        _ ≤ (U_big.card : ℝ) := hU_card
    have h2 : (2 : ℝ) ^ ((N : ℝ) * (shannonEntropy w + μ_min - ε)) =
        (2 : ℝ) ^ ((N : ℝ) * shannonEntropy w) * (2 : ℝ) ^ ((N : ℝ) * (μ_min - ε)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have h3 : ((typeClass N cPat).card : ℝ) * (U.card : ℝ) ≤
        (2 : ℝ) ^ ((N : ℝ) * shannonEntropy w) * (U.card : ℝ) :=
      mul_le_mul_of_nonneg_right hTC_card (Nat.cast_nonneg _)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((N : ℝ) * shannonEntropy w) := by positivity
    exact le_of_mul_le_mul_left (by linarith) hpos
  have hcw_pt : ∀ (u : Fin N → (Σ r : Fin L, Φ r)) (j : Fin 3) (t : Fin N),
      (⟨(u t).1, (u t).2.1 j⟩ : B_big) = coordWord (toSig.symm u) j (eFin.symm t) := fun u j t => by
    simp only [coordWord_apply, toSig, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
      Equiv.symm_symm,
      eΦ, Equiv.coe_fn_mk, emb, Function.comp_apply]
    exact congrArg (fun s : Fin N => (⟨(u s).1, (u s).2.1 j⟩ : B_big))
      (eFin.apply_symm_apply t).symm
  refine ⟨pat₀, mem_typeClass.mp hpat₀_mem, U, ?_, ?_, ?_, ?_, hU_lb⟩
  · intro u hu t
    exact congrFun (Finset.mem_filter.mp hu).2 t
  · intro u hu r x
    exact hUall_cnt u (Finset.mem_filter.mp hu).1 r x
  · intro j u₁ hu₁ u₂ hu₂ hEq
    have hu₁' := (Finset.mem_filter.mp hu₁).1
    have hu₂' := (Finset.mem_filter.mp hu₂).1
    obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hu₁'
    obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp hu₂'
    have hcw : coordWord w₁ j = coordWord w₂ j := by
      funext t'
      have ht := congrFun hEq (eFin t')
      simpa only [hcw_pt, Equiv.symm_apply_apply] using ht
    exact congrArg toSig (hU_inj j hw₁ hw₂ hcw)
  · intro v hv
    have hv_big : toSig.symm v ∈ U_big := by
      refine hU_closed (toSig.symm v) fun j => ?_
      obtain ⟨u, hu, hEq⟩ := Finset.mem_image.mp (hv j)
      obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu).1
      refine Finset.mem_image.mpr ⟨w₀, hw₀, ?_⟩
      funext t'
      have ht := congrFun hEq (eFin t')
      simpa only [hcw_pt, Equiv.symm_apply_apply] using ht
    have hv_all : v ∈ U_all := Finset.mem_image.mpr ⟨toSig.symm v, hv_big, toSig.apply_symm_apply v⟩
    have hv_pat : patOf v = pat₀ := by
      obtain ⟨u, hu, hEq⟩ := Finset.mem_image.mp (hv 0)
      funext t
      have ht := congrArg (fun q : B_big => q.1) (congrFun hEq t)
      have hp := congrFun (Finset.mem_filter.mp hu).2 t
      exact ht.symm.trans hp
    exact Finset.mem_filter.mpr ⟨hv_all, hv_pat⟩

/-! ### Section 3: Multi-stage Direct-Sum / Diagonal Chaining Helpers -/

/-- Associativity of diagonal Kronecker products:
`⟨p₁⟩ ⊗ (⟨p₂⟩ ⊗ T) ≅ ⟨p₁ * p₂⟩ ⊗ T`. -/
theorem diag_kron_diag_kron_isEquiv {F : Type*} [CommSemiring F] {ι : Type*} {X : ι → Type*}
    (p₁ p₂ : ℕ) (T : Tensor F X) :
    IsEquiv ((Tensor.diag F ι (Fin (p₁ * p₂))).kron T)
      ((Tensor.diag F ι (Fin p₁)).kron ((Tensor.diag F ι (Fin p₂)).kron T)) := by
  let fM : ∀ i : ι, (Fin p₁ × (Fin p₂ × X i)) ≃ (Fin (p₁ * p₂) × X i) := fun i =>
    (Equiv.prodAssoc (Fin p₁) (Fin p₂) (X i)).symm.trans
      (Equiv.prodCongr finProdFinEquiv (Equiv.refl (X i)))
  refine ⟨Equiv.refl ι, fM, fun idx => ?_⟩
  change ((Tensor.diag F ι (Fin (p₁ * p₂))).kron T) idx =
    ((Tensor.diag F ι (Fin p₁)).kron ((Tensor.diag F ι (Fin p₂)).kron T))
      (fun i => (fM i).symm (idx i))
  have hfM : ∀ i : ι, (fM i).symm (idx i) =
      ((finProdFinEquiv.symm (idx i).1).1, ((finProdFinEquiv.symm (idx i).1).2, (idx i).2)) :=
    fun _ => rfl
  simp only [Tensor.kron_apply, Tensor.diag_apply]
  rw [← mul_assoc]
  congr 1
  have hiff : (∃ k : Fin (p₁ * p₂), ∀ i : ι, (idx i).1 = k) ↔
      (∃ k₁ : Fin p₁, ∀ i : ι, ((fM i).symm (idx i)).1 = k₁) ∧
      (∃ k₂ : Fin p₂, ∀ i : ι, ((fM i).symm (idx i)).2.1 = k₂) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨⟨(finProdFinEquiv.symm k).1, fun i => ?_⟩,
        ⟨(finProdFinEquiv.symm k).2, fun i => ?_⟩⟩
      · rw [hfM i, hk i]
      · rw [hfM i, hk i]
    · rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
      refine ⟨finProdFinEquiv (k₁, k₂), fun i => ?_⟩
      apply finProdFinEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      have h1 := hk₁ i; rw [hfM i] at h1
      have h2 := hk₂ i; rw [hfM i] at h2
      exact Prod.ext h1 h2
  by_cases h1 : ∃ k₁ : Fin p₁, ∀ i : ι, ((fM i).symm (idx i)).1 = k₁ <;>
    by_cases h2 : ∃ k₂ : Fin p₂, ∀ i : ι, ((fM i).symm (idx i)).2.1 = k₂
  · have h : ∃ k : Fin (p₁ * p₂), ∀ i : ι, (idx i).1 = k := hiff.mpr ⟨h1, h2⟩
    simp [h, h1, h2]
  · have h : ¬ ∃ k : Fin (p₁ * p₂), ∀ i : ι, (idx i).1 = k := fun hc => h2 (hiff.mp hc).2
    simp [h, h1, h2]
  · have h : ¬ ∃ k : Fin (p₁ * p₂), ∀ i : ι, (idx i).1 = k := fun hc => h1 (hiff.mp hc).1
    simp [h, h1, h2]
  · have h : ¬ ∃ k : Fin (p₁ * p₂), ∀ i : ι, (idx i).1 = k := fun hc => h1 (hiff.mp hc).1
    simp [h, h1, h2]

/-- Chaining a uniform direct-sum restriction inside another uniform direct sum:
if `⟨p₁⟩ ⊗ M₁` has border rank `≤ R` and `⟨p₂⟩ ⊗ M₂ ⪯ M₁`, then `⟨p₁ * p₂⟩ ⊗ M₂` has
border rank `≤ R`. -/
theorem hasBorderRankLe_dsum_chain {F : Type*} [CommSemiring F] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {X Y : ι → Type*} [∀ i, Fintype (X i)]
    {M₁ : Tensor F X} {M₂ : Tensor F Y} {p₁ p₂ R : ℕ}
    (h1 : HasBorderRankLe (Tensor.dsum fun _ : Fin p₁ => M₁) R)
    (h2 : IsRestriction (Tensor.dsum fun _ : Fin p₂ => M₂) M₁) :
    HasBorderRankLe (Tensor.dsum fun _ : Fin (p₁ * p₂) => M₂) R := by
  rw [Tensor.dsum_const_eq_diag_kron] at h1 h2 ⊢
  have hres : IsRestriction
      ((Tensor.diag F ι (Fin p₁)).kron ((Tensor.diag F ι (Fin p₂)).kron M₂))
      ((Tensor.diag F ι (Fin p₁)).kron M₁) := (IsRestriction.refl _).kron h2
  exact (h1.of_isRestriction hres).of_isEquiv (diag_kron_diag_kron_isEquiv p₁ p₂ M₂)

/-- Reindexing `Tensor.dsum (fun _ : κ => T)` along an equivalence `κ ≃ Fin p`. -/
theorem dsum_equiv_fin {F : Type*} [Zero F] {ι κ : Type*} {X : ι → Type*} {p : ℕ}
    (e : κ ≃ Fin p) (T : Tensor F X) :
    IsEquiv (Tensor.dsum fun _ : Fin p => T) (Tensor.dsum fun _ : κ => T) := by
  let fM : ∀ i : ι, (κ × X i) ≃ (Fin p × X i) := fun i => Equiv.prodCongr e (Equiv.refl (X i))
  refine ⟨Equiv.refl ι, fM, fun idx => ?_⟩
  change Tensor.dsum (fun _ : Fin p => T) idx =
    Tensor.dsum (fun _ : κ => T) (fun i => (fM i).symm (idx i))
  simp only [Tensor.dsum_apply, fM, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply,
    Prod.map, Equiv.refl_apply]
  by_cases h : ∃ k : Fin p, ∀ i : ι, (idx i).1 = k
  · rcases h with ⟨k, hk⟩
    have h' : ∃ j : κ, ∀ i : ι, e.symm (idx i).1 = j := ⟨e.symm k, fun i => by rw [hk i]⟩
    simp [show ∃ k : Fin p, ∀ i : ι, (idx i).1 = k from ⟨k, hk⟩, h']
  · have h' : ¬ ∃ j : κ, ∀ i : ι, e.symm (idx i).1 = j := by
      rintro ⟨j, hj⟩
      exact h ⟨e j, fun i => by rw [← hj i, Equiv.apply_symm_apply]⟩
    simp [h, h']

end

end Papers.arxiv_2602_11975
