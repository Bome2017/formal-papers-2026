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

public import PaperLib.Combinatorics.SimpleGraph.Energetic
public import PaperLib.Combinatorics.SimpleGraph.UnitGain
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2610_24146.Basic
public import Papers.arxiv_2610_24146.RookGraphs

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic.TFAE
import Papers.arxiv_2610_24146.EqualityMain
import Papers.arxiv_2610_24146.EqualityStructure
import Papers.arxiv_2610_24146.LowerBound
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Consequences, Balance Trichotomy, Unsigned Extremal Graphs, and Counterexamples

This module formalizes Section 6 of Samanta, Deepshikha, and Das (`arXiv:2610.24146`):
parameters and uniform vertex energy of connected extremal signed graphs (`cor-inv`), the
balance and antibalance trichotomy (`thm-balance` and the overlap remark), Mojallal's
characterization of extremal unsigned graphs (`cor-unsigned`), the `K_3 □ K_3` separation
example (`ex-K3K3`), and the complex unit gain graph counterexample on `K_3` (`ex-gain`).
-/

public section

namespace Papers.arxiv_2610_24146

open SimpleGraph Matrix
open scoped Polynomial

/-! ### 1. Parameters of Connected Extremal Signed Graphs -/

section Invariants

/-- Parameters and uniform vertex energy of a connected extremal signed graph switching-isomorphic
to an additive rook graph `Rook_N(a, b)` with `N ≥ 1` and `a ≠ 0 ∨ b ≠ 0`. -/
theorem connected_extremal_invariants {V : Type*} [Fintype V] {S : SignedGraph V}
    (hconn : S.ground.Connected) {N : ℕ} (hN : 1 ≤ N) {a b : Fin N → ℕ}
    (hab : a ≠ 0 ∨ b ≠ 0) (hiso : S.IsSwitchingIso (additiveRookGraph a b)) :
    Fintype.card V = N * rookOrder a b ∧
      S.ground.indepNum = rookOrder a b ∧
      signedEnergy S = 2 * (((N - 1) * rookOrder a b : ℕ) : ℝ) ∧
      ∀ v : V, adjAbs S v v = 2 * ((N : ℝ) - 1) / N := by
  obtain ⟨e⟩ := hiso.ground_nonempty_iso
  have hcard_eq : Fintype.card V = N * rookOrder a b :=
    (Fintype.card_congr e.toEquiv).trans (card_gridVertex_additiveMatrix a b)
  have hind_eq : S.ground.indepNum = rookOrder a b :=
    (indepNum_eq_of_iso e).trans (indepNum_additiveRookGraph a b)
  have hτ_eq : S.ground.vertexCoverNum.toNat = (N - 1) * rookOrder a b :=
    (vertexCoverNum_toNat_eq_of_iso e).trans (vertexCoverNum_toNat_additiveRookGraph a b)
  have heq : signedEnergy S = 2 * (S.ground.vertexCoverNum.toNat : ℝ) :=
    signedEnergy_additiveRookGraph hN hiso
  have hE_eq : signedEnergy S = 2 * (((N - 1) * rookOrder a b : ℕ) : ℝ) := by
    rw [heq, hτ_eq]
  refine ⟨hcard_eq, hind_eq, hE_eq, fun v ↦ ?_⟩
  have hℓ : 1 ≤ rookOrder a b := (one_le_rookOrder_iff a b).mpr hab
  by_cases hcard1 : Fintype.card V = 1
  · have hN1 : N = 1 := by
      have hmul : N * rookOrder a b = 1 := hcard_eq.symm.trans hcard1
      exact Nat.eq_one_of_mul_eq_one_right hmul
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
    have htr : (adjAbs S).trace = 0 := by
      rw [adjAbs_trace, signedEnergy_eq_zero_of_subsingleton S]
    have hdiag : adjAbs S v v = 0 := by
      have hsum : (adjAbs S).trace = adjAbs S v v := by
        rw [Matrix.trace]
        exact Finset.sum_eq_single v (fun u _ hne ↦ absurd (Subsingleton.elim u v) hne)
          (fun hm ↦ absurd (Finset.mem_univ v) hm)
      exact hsum.symm.trans htr
    rw [hdiag, hN1]
    norm_num
  · have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
    have hcard2 : 2 ≤ Fintype.card V := by omega
    rw [adjAbs_diag_eq_two_mul_coverRatio hconn hcard2 heq v, coverRatio_def, hτ_eq, hcard_eq]
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    have hℓ_ne : (rookOrder a b : ℝ) ≠ 0 := by positivity
    push_cast [Nat.cast_sub hN]
    field_simp

end Invariants

/-! ### 2. Nonempty Row and Column Counts and Balance Trichotomy -/

section BalanceTrichotomy

/-- Number of rows of `W` containing at least one strictly positive entry. -/
noncomputable def nonemptyRowCount {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin s ↦ ∃ j : Fin t, 0 < W i j).card

theorem nonemptyRowCount_def {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ)
    [DecidablePred fun i : Fin s ↦ ∃ j : Fin t, 0 < W i j] :
    nonemptyRowCount W =
      (Finset.univ.filter fun i : Fin s ↦ ∃ j : Fin t, 0 < W i j).card := by
  classical
  unfold nonemptyRowCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Number of columns of `W` containing at least one strictly positive entry. -/
noncomputable def nonemptyColCount {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) : ℕ := by
  classical exact (Finset.univ.filter fun j : Fin t ↦ ∃ i : Fin s, 0 < W i j).card

theorem nonemptyColCount_def {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ)
    [DecidablePred fun j : Fin t ↦ ∃ i : Fin s, 0 < W i j] :
    nonemptyColCount W =
      (Finset.univ.filter fun j : Fin t ↦ ∃ i : Fin s, 0 < W i j).card := by
  classical
  unfold nonemptyColCount
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

@[simp]
theorem nonemptyRowCount_transpose {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) :
    nonemptyRowCount Wᵀ = nonemptyColCount W := by
  classical
  rw [nonemptyRowCount_def, nonemptyColCount_def]
  congr 1
  ext j
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Matrix.transpose_apply]

@[simp]
theorem nonemptyColCount_transpose {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) :
    nonemptyColCount Wᵀ = nonemptyRowCount W := by
  classical
  rw [nonemptyColCount_def, nonemptyRowCount_def]
  congr 1
  ext i
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Matrix.transpose_apply]

private lemma additiveRookGraph_edgeSign_eq {N : ℕ} {a b : Fin N → ℕ}
    {u v : GridVertex (additiveMatrix a b)} (h : (additiveRookGraph a b).ground.Adj u v)
    (h' : (signedGridGraph (additiveMatrix a b)).ground.Adj u v) :
    (additiveRookGraph a b).edgeSign h =
      (signedGridGraph (additiveMatrix a b)).edgeSign h' := by
  suffices ∀ (S : SignedGraph (GridVertex (additiveMatrix a b)))
      (_ : S = signedGridGraph (additiveMatrix a b)) (h1 : S.ground.Adj u v),
      S.edgeSign h1 = (signedGridGraph (additiveMatrix a b)).edgeSign h' from
    this _ (additiveRookGraph_def a b) h
  rintro _ rfl _
  rfl

private lemma additiveRookGraph_edgeSign_of_row {N : ℕ} {a b : Fin N → ℕ}
    {u v : GridVertex (additiveMatrix a b)} (h : (additiveRookGraph a b).ground.Adj u v)
    (hr : u.1.1 = v.1.1) :
    (additiveRookGraph a b).edgeSign h = 1 := by
  have h' : (signedGridGraph (additiveMatrix a b)).ground.Adj u v := by
    rwa [← additiveRookGraph_def]
  exact (additiveRookGraph_edgeSign_eq h h').trans
    (signedGridGraph_edgeSign_of_row (additiveMatrix a b) h' hr)

private lemma additiveRookGraph_edgeSign_of_col {N : ℕ} {a b : Fin N → ℕ}
    {u v : GridVertex (additiveMatrix a b)} (h : (additiveRookGraph a b).ground.Adj u v)
    (hc : u.1.2 = v.1.2) :
    (additiveRookGraph a b).edgeSign h = -1 := by
  have h' : (signedGridGraph (additiveMatrix a b)).ground.Adj u v := by
    rwa [← additiveRookGraph_def]
  exact (additiveRookGraph_edgeSign_eq h h').trans
    (signedGridGraph_edgeSign_of_col (additiveMatrix a b) h' hc)

private lemma not_isBalanced_of_three_le_nonemptyRowCount {N : ℕ} (hN : 1 ≤ N)
    {a b : Fin N → ℕ} (hr : 3 ≤ nonemptyRowCount (additiveMatrix a b)) :
    ¬ IsBalanced (additiveRookGraph a b) := by
  classical
  rw [nonemptyRowCount_def] at hr
  set R := Finset.univ.filter fun i : Fin N ↦ ∃ j : Fin N, 0 < additiveMatrix a b i j
  obtain ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, h₁₂, h₁₃, h₂₃⟩ :=
    Finset.two_lt_card.mp (by omega : 2 < R.card)
  have hcol : ∃ j : Fin N,
      0 < additiveMatrix a b i₁ j ∧
      0 < additiveMatrix a b i₂ j ∧
      0 < additiveMatrix a b i₃ j := by
    by_cases hb : ∃ j : Fin N, 0 < b j
    · obtain ⟨j, hj⟩ := hb
      refine ⟨j, ?_, ?_, ?_⟩ <;> simp [additiveMatrix_apply, Nat.add_pos_right _ hj]
    · push Not at hb
      have hb0 : ∀ j : Fin N, b j = 0 := fun j ↦ Nat.eq_zero_of_le_zero (hb j)
      have ha₁ : 0 < a i₁ := by
        obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi₁).2
        simpa [additiveMatrix_apply, hb0 j] using hj
      have ha₂ : 0 < a i₂ := by
        obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi₂).2
        simpa [additiveMatrix_apply, hb0 j] using hj
      have ha₃ : 0 < a i₃ := by
        obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi₃).2
        simpa [additiveMatrix_apply, hb0 j] using hj
      let j₀ : Fin N := ⟨0, hN⟩
      exact ⟨j₀, by simp [additiveMatrix_apply, hb0 j₀, ha₁],
        by simp [additiveMatrix_apply, hb0 j₀, ha₂],
        by simp [additiveMatrix_apply, hb0 j₀, ha₃]⟩
  obtain ⟨j, hj₁, hj₂, hj₃⟩ := hcol
  let u : GridVertex (additiveMatrix a b) := ⟨(i₁, j), ⟨0, hj₁⟩⟩
  let v : GridVertex (additiveMatrix a b) := ⟨(i₂, j), ⟨0, hj₂⟩⟩
  let w : GridVertex (additiveMatrix a b) := ⟨(i₃, j), ⟨0, hj₃⟩⟩
  have huv : (additiveRookGraph a b).ground.Adj u v := by
    rw [additiveRookGraph_def, signedGridGraph_ground_adj_iff]
    exact Or.inr ⟨rfl, h₁₂⟩
  have hvw : (additiveRookGraph a b).ground.Adj v w := by
    rw [additiveRookGraph_def, signedGridGraph_ground_adj_iff]
    exact Or.inr ⟨rfl, h₂₃⟩
  have hwu : (additiveRookGraph a b).ground.Adj w u := by
    rw [additiveRookGraph_def, signedGridGraph_ground_adj_iff]
    exact Or.inr ⟨rfl, h₁₃.symm⟩
  have hsu : (additiveRookGraph a b).edgeSign huv = -1 :=
    additiveRookGraph_edgeSign_of_col huv rfl
  have hsv : (additiveRookGraph a b).edgeSign hvw = -1 :=
    additiveRookGraph_edgeSign_of_col hvw rfl
  have hsw : (additiveRookGraph a b).edgeSign hwu = -1 :=
    additiveRookGraph_edgeSign_of_col hwu rfl
  refine not_isBalanced_of_negTriangle huv hvw hwu ?_
  rw [hsu, hsv, hsw]
  decide

private lemma isSwitchingIso_top_fin_one_of_subsingleton {V : Type*} [Nonempty V]
    [Subsingleton V] (S : SignedGraph V) :
    S.IsSwitchingIso (⊤ : SimpleGraph (Fin 1)).toAllPos := by
  let e : V ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ Classical.arbitrary V
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  refine (SignedGraph.IsSignedIso.isSwitchingIso ⟨{ toIso := ?_, map_edgeSign' := ?_ }⟩)
  · exact
      { toEquiv := e
        map_rel_iff' := fun {u v} ↦ by
          have huv : u = v := Subsingleton.elim u v
          subst huv
          simp }
  · intro u v huv
    exact False.elim (huv.ne (Subsingleton.elim u v))

private lemma neg_top_fin_one_toAllPos :
    (-(⊤ : SimpleGraph (Fin 1)).toAllPos) = (⊤ : SimpleGraph (Fin 1)).toAllPos := by
  refine SignedGraph.ext_edgeSign rfl fun u v h _ ↦ ?_
  exact False.elim (h.ne (Subsingleton.elim u v))

private lemma isSwitchingIso_top_fin_one_of_rook_one {a b : Fin 1 → ℕ}
    (hconn : (additiveRookGraph a b).ground.Connected) :
    (additiveRookGraph a b).IsSwitchingIso (⊤ : SimpleGraph (Fin 1)).toAllPos := by
  have _ := hconn.nonempty
  have hsub : Subsingleton (GridVertex (additiveMatrix a b)) := by
    refine ⟨fun u v ↦ ?_⟩
    by_contra hne
    obtain ⟨wk⟩ := hconn u v
    cases wk with
    | nil => exact hne rfl
    | @cons _ w _ hadj _ =>
      rw [additiveRookGraph_def, signedGridGraph_ground_adj_iff] at hadj
      have hr : u.1.1 = w.1.1 := Subsingleton.elim _ _
      have hc : u.1.2 = w.1.2 := Subsingleton.elim _ _
      rcases hadj with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2 hc
      · exact h2 hr
  exact isSwitchingIso_top_fin_one_of_subsingleton (additiveRookGraph a b)

private lemma isSwitchingIso_completeEquipartite_two_of_rook_two (a b : Fin 2 → ℕ) :
    (additiveRookGraph a b).IsSwitchingIso
      (SimpleGraph.completeEquipartiteGraph 2 (rookOrder a b)).toAllPos := by
  classical
  let W := additiveMatrix a b
  let Γ := additiveRookGraph a b
  let ℓ := rookOrder a b
  let η : GridVertex W → ℤˣ := fun v ↦ if v.1.1 = 1 then -1 else 1
  let A := {v : GridVertex W // v.1.1 = v.1.2}
  let B := {v : GridVertex W // v.1.1 ≠ v.1.2}
  have hcardA : Fintype.card A = ℓ := by
    let eA : A ≃ Σ i : Fin 2, Fin (W i i) :=
      { toFun := fun ⟨⟨⟨i, j⟩, k⟩, hij⟩ ↦ ⟨i, Fin.cast (by dsimp only at hij; rw [hij]) k⟩
        invFun := fun ⟨i, k⟩ ↦ ⟨⟨(i, i), k⟩, rfl⟩
        left_inv := fun ⟨⟨⟨i, j⟩, k⟩, hij⟩ ↦ by
          dsimp only at hij
          subst hij
          rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr eA, Fintype.card_sigma]
    simp only [Fintype.card_fin, Fin.sum_univ_two, W, ℓ, rookOrder_def, additiveMatrix_apply]
    omega
  have hcardB : Fintype.card B = ℓ := by
    let hneq : ∀ x y : Fin 2, x ≠ y → y = x + 1 := by decide
    let eB : B ≃ Σ i : Fin 2, Fin (W i (i + 1)) :=
      { toFun := fun ⟨⟨⟨i, j⟩, k⟩, hij⟩ ↦
          ⟨i, Fin.cast (by dsimp only at hij; rw [hneq i j hij]) k⟩
        invFun := fun ⟨i, k⟩ ↦ ⟨⟨(i, i + 1), k⟩, (by decide : ∀ x : Fin 2, x ≠ x + 1) i⟩
        left_inv := fun ⟨⟨⟨i, j⟩, k⟩, hij⟩ ↦ by
          dsimp only at hij
          have hji : j = i + 1 := hneq i j hij
          subst hji
          rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr eB, Fintype.card_sigma]
    simp only [Fintype.card_fin, Fin.sum_univ_two, W, ℓ, rookOrder_def, additiveMatrix_apply]
    change (a 0 + b 1) + (a 1 + b 0) = (a 0 + a 1) + (b 0 + b 1)
    omega
  let e0 : A ≃ Fin ℓ := Fintype.equivFinOfCardEq hcardA
  let e1 : B ≃ Fin ℓ := Fintype.equivFinOfCardEq hcardB
  let eV : GridVertex W ≃ Fin 2 × Fin ℓ :=
    { toFun := fun v ↦
        if h : v.1.1 = v.1.2 then (0, e0 ⟨v, h⟩) else (1, e1 ⟨v, h⟩)
      invFun := fun (p, k) ↦ if p = 0 then (e0.symm k).1 else (e1.symm k).1
      left_inv := fun v ↦ by
        by_cases hv : v.1.1 = v.1.2 <;> simp [hv]
      right_inv := fun (p, k) ↦ by
        fin_cases p
        · simp [(e0.symm k).2]
        · simp [(e1.symm k).2] }
  have hadj_iff : ∀ u v : GridVertex W,
      (SimpleGraph.completeEquipartiteGraph 2 ℓ).Adj (eV u) (eV v) ↔ Γ.ground.Adj u v := by
    intro u v
    dsimp only [Γ]
    rw [SimpleGraph.completeEquipartiteGraph_adj, additiveRookGraph_def,
      signedGridGraph_ground_adj_iff]
    dsimp only [eV, Equiv.coe_fn_mk]
    rcases u with ⟨⟨i₁, j₁⟩, _⟩
    rcases v with ⟨⟨i₂, j₂⟩, _⟩
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp [Xor]
  let φ : SignedGraph.SignedIso (Γ.switchBy η)
      (SimpleGraph.completeEquipartiteGraph 2 ℓ).toAllPos :=
    { toIso :=
        { toEquiv := eV
          map_rel_iff' := fun {u v} ↦ by
            rw [SignedGraph.ground_toAllPos, SignedGraph.ground_switchBy]
            exact hadj_iff u v }
      map_edgeSign' := fun {u v} h ↦ by
        refine (SignedGraph.edgeSign_toAllPos _ _).trans ?_
        refine Eq.trans ?_ (SignedGraph.edgeSign_switchBy Γ η h).symm
        have h' : (additiveRookGraph a b).ground.Adj u v := h
        have h_xor := h'
        rw [additiveRookGraph_def, signedGridGraph_ground_adj_iff] at h_xor
        rcases h_xor with ⟨hr, hc⟩ | ⟨hc, hr⟩
        · have hs : (additiveRookGraph a b).edgeSign h' = 1 :=
            additiveRookGraph_edgeSign_of_row h' hr
          have hη : η u = η v := by simp [η, hr]
          change 1 = η u * (additiveRookGraph a b).edgeSign h' * η v
          rw [hs, mul_one, hη, Int.units_mul_self]
        · have hs : (additiveRookGraph a b).edgeSign h' = -1 :=
            additiveRookGraph_edgeSign_of_col h' hc
          have hη : η u * η v = -1 := by
            have hmul : ∀ x y : Fin 2, x ≠ y →
                (if x = 1 then (-1 : ℤˣ) else 1) * (if y = 1 then -1 else 1) = -1 := by
              decide
            exact hmul u.1.1 v.1.1 hr
          change 1 = η u * (additiveRookGraph a b).edgeSign h' * η v
          calc (1 : ℤˣ) = (-1) * (-1) := by decide
            _ = (η u * η v) * (additiveRookGraph a b).edgeSign h' := by rw [hη, hs]
            _ = η u * (additiveRookGraph a b).edgeSign h' * η v := by ac_rfl }
  exact (Γ.isSwitchingEquiv_of_switchBy η).isSwitchingIso.trans
    (SignedGraph.IsSignedIso.isSwitchingIso ⟨φ⟩)

private lemma perm_fin_map_two {N : ℕ} (hN : 3 ≤ N) {i₁ i₂ : Fin N} (h₁₂ : i₁ ≠ i₂) :
    ∃ σ : Equiv.Perm (Fin N), σ ⟨0, by omega⟩ = i₁ ∧ σ ⟨1, by omega⟩ = i₂ := by
  let z0 : Fin N := ⟨0, by omega⟩
  let z1 : Fin N := ⟨1, by omega⟩
  have hz : z0 ≠ z1 := fun h ↦ by have := congrArg Fin.val h; simp [z0, z1] at this
  let σ₁ : Equiv.Perm (Fin N) := Equiv.swap z0 i₁
  let j : Fin N := σ₁.symm i₂
  have hj0 : j ≠ z0 := by
    intro h
    have h' : σ₁ j = σ₁ z0 := congrArg σ₁ h
    simp only [j, σ₁, Equiv.apply_symm_apply, Equiv.swap_apply_left] at h'
    exact h₁₂ h'.symm
  refine ⟨(Equiv.swap z1 j).trans σ₁, ?_, ?_⟩
  · change σ₁ (Equiv.swap z1 j z0) = i₁
    rw [Equiv.swap_apply_of_ne_of_ne hz hj0.symm]
    exact Equiv.swap_apply_left z0 i₁
  · change σ₁ (Equiv.swap z1 j z1) = i₂
    rw [Equiv.swap_apply_left]
    exact σ₁.apply_symm_apply i₂

/-- Balance characterization for a connected extremal signed graph switching-isomorphic to an
additive rook graph: balancedness holds iff the board has at most two nonempty rows iff the graph
is switching-isomorphic to `K₁`, `K_{x,...,x}` (`r ≥ 2`), or `H_r(x, y)` (`r ≥ 3`). -/
theorem isBalanced_tfae_of_connected_switchingIso_rook {V : Type*}
    {S : SignedGraph V} (hconn : S.ground.Connected) {N : ℕ} (hN : 1 ≤ N)
    {a b : Fin N → ℕ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hiso : S.IsSwitchingIso (additiveRookGraph a b)) :
    List.TFAE
      [IsBalanced S,
       nonemptyRowCount (additiveMatrix a b) ≤ 2,
       S.IsSwitchingIso (⊤ : SimpleGraph (Fin 1)).toAllPos ∨
         (∃ r x : ℕ, 2 ≤ r ∧ 1 ≤ x ∧
           S.IsSwitchingIso (SimpleGraph.completeEquipartiteGraph r x).toAllPos) ∨
         (∃ r x y : ℕ, 3 ≤ r ∧ 1 ≤ x ∧ 1 ≤ y ∧
           S.IsSwitchingIso (graphH r x y).toAllPos)] := by
  classical
  tfae_have 1 → 2 := by
    intro hbal
    rw [isBalanced_iff_of_isSwitchingIso hiso] at hbal
    by_contra! hgt
    exact not_isBalanced_of_three_le_nonemptyRowCount hN hgt hbal
  tfae_have 2 → 3 := by
    intro hrow
    obtain ⟨e⟩ := hiso.ground_nonempty_iso
    have hconnΓ : (additiveRookGraph a b).ground.Connected :=
      (SimpleGraph.Iso.connected_iff e).mp hconn
    have hℓ : 1 ≤ rookOrder a b := (one_le_rookOrder_iff a b).mpr hab
    by_cases hN1 : N = 1
    · subst hN1
      left
      exact hiso.trans (isSwitchingIso_top_fin_one_of_rook_one hconnΓ)
    · by_cases hN2 : N = 2
      · subst hN2
        right; left
        exact ⟨2, rookOrder a b, le_rfl, hℓ,
          hiso.trans (isSwitchingIso_completeEquipartite_two_of_rook_two a b)⟩
      · have hN3 : 3 ≤ N := by omega
        have hb0 : b = 0 := by
          by_contra hb
          obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hb
          have hj₀_pos : 0 < b j₀ := Nat.pos_of_ne_zero hj₀
          have huniv :
              (Finset.univ.filter fun i : Fin N ↦ ∃ j : Fin N, 0 < additiveMatrix a b i j) =
                Finset.univ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact ⟨j₀, by simp [additiveMatrix_apply, Nat.add_pos_right _ hj₀_pos]⟩
          rw [nonemptyRowCount_def, huniv, Finset.card_univ, Fintype.card_fin] at hrow
          omega
        subst hb0
        have ha : a ≠ 0 := hab.resolve_right (fun h ↦ h rfl)
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
        let R := Finset.univ.filter fun i : Fin N ↦ ∃ j : Fin N, 0 < additiveMatrix a 0 i j
        have hR_mem : ∀ i : Fin N, i ∈ R ↔ 0 < a i := fun i ↦ by
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, additiveMatrix_apply,
            Pi.zero_apply, add_zero]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨0, hN⟩, h⟩⟩
        have hR_pos : 1 ≤ R.card := Finset.card_pos.mpr
          ⟨i₀, (hR_mem i₀).mpr (Nat.pos_of_ne_zero hi₀)⟩
        have hR_le : R.card ≤ 2 := by
          rw [nonemptyRowCount_def] at hrow
          refine le_trans (le_of_eq (congrArg Finset.card ?_)) hrow
          ext i
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Nat.eq_or_lt_of_le hR_le with hR2 | hR1
        · obtain ⟨i₁, i₂, h₁₂, hReq⟩ := Finset.card_eq_two.mp hR2
          have hi₁_mem : i₁ ∈ R := hReq ▸ Finset.mem_insert_self i₁ {i₂}
          have hi₂_mem : i₂ ∈ R := hReq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂)
          have hx : 1 ≤ a i₁ := (hR_mem i₁).mp hi₁_mem
          have hy : 1 ≤ a i₂ := (hR_mem i₂).mp hi₂_mem
          have ha_zero : ∀ i : Fin N, i ≠ i₁ → i ≠ i₂ → a i = 0 := fun i h1 h2 ↦ by
            by_contra h0
            have him : i ∈ R := (hR_mem i).mpr (Nat.pos_of_ne_zero h0)
            rw [hReq] at him
            simp [h1, h2] at him
          let x := a i₁
          let y := a i₂
          let a' : Fin N → ℕ := fun i ↦ if i.1 = 0 then x else if i.1 = 1 then y else 0
          obtain ⟨σ, hσ0, hσ1⟩ := perm_fin_map_two hN3 h₁₂
          have ha_eq : ∀ i j : Fin N, additiveMatrix a 0 (σ i) j = additiveMatrix a' 0 i j := by
            intro i j
            simp only [additiveMatrix_apply, Pi.zero_apply, add_zero, a']
            by_cases hi0 : i.1 = 0
            · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0
              rw [hi', hσ0]
              simp [x]
            · by_cases hi1 : i.1 = 1
              · have hi' : i = ⟨1, by omega⟩ := Fin.ext hi1
                rw [hi', hσ1]
                simp [y]
              · have hne0 : σ i ≠ i₁ := fun h ↦
                  hi0 (congrArg Fin.val (σ.injective (h.trans hσ0.symm)))
                have hne1 : σ i ≠ i₂ := fun h ↦
                  hi1 (congrArg Fin.val (σ.injective (h.trans hσ1.symm)))
                simp [hi0, hi1, ha_zero (σ i) hne0 hne1]
          have hsupp : ∀ i' j' : Fin N, 0 < additiveMatrix a 0 i' j' →
              (∃ i, σ i = i') ∧ (∃ j, j = j') :=
            fun i' j' _ ↦ ⟨⟨σ.symm i', σ.apply_symm_apply i'⟩, ⟨j', rfl⟩⟩
          have hiso_grid : (additiveRookGraph a' 0).IsSignedIso (additiveRookGraph a 0) := by
            rw [additiveRookGraph_def, additiveRookGraph_def]
            exact (signedGridGraph_iso_of_embeddings σ.toEmbedding (Function.Embedding.refl _)
              ha_eq hsupp).1
          have hiso_H := ex_members_graphH_pos_switchingIso (by omega : 2 ≤ N) x y
          change (graphH N x y).toAllPos.IsSwitchingIso (additiveRookGraph a' 0) at hiso_H
          right; right
          exact ⟨N, x, y, hN3, hx, hy,
            hiso.trans (hiso_grid.symm.isSwitchingIso.trans hiso_H.symm)⟩
        · have hR_eq1 : R.card = 1 := by omega
          obtain ⟨i₁, hReq⟩ := Finset.card_eq_one.mp hR_eq1
          have hi₁_mem : i₁ ∈ R := hReq ▸ Finset.mem_singleton_self i₁
          have hx : 1 ≤ a i₁ := (hR_mem i₁).mp hi₁_mem
          have ha_zero : ∀ i : Fin N, i ≠ i₁ → a i = 0 := fun i h1 ↦ by
            by_contra h0
            have him : i ∈ R := (hR_mem i).mpr (Nat.pos_of_ne_zero h0)
            rw [hReq] at him
            simp [h1] at him
          let x := a i₁
          let a' : Fin N → ℕ := fun i ↦ if i.1 = 0 then x else 0
          let σ : Equiv.Perm (Fin N) := Equiv.swap ⟨0, by omega⟩ i₁
          have ha_eq : ∀ i j : Fin N, additiveMatrix a 0 (σ i) j = additiveMatrix a' 0 i j := by
            intro i j
            simp only [additiveMatrix_apply, Pi.zero_apply, add_zero, a']
            by_cases hi0 : i.1 = 0
            · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0
              rw [hi']
              simp [σ, x]
            · have hne : σ i ≠ i₁ := by
                intro h
                have h0 : i = ⟨0, by omega⟩ := σ.injective (by simp [h, σ])
                exact hi0 (congrArg Fin.val h0)
              simp [hi0, ha_zero (σ i) hne]
          have hsupp : ∀ i' j' : Fin N, 0 < additiveMatrix a 0 i' j' →
              (∃ i, σ i = i') ∧ (∃ j, j = j') :=
            fun i' j' _ ↦ ⟨⟨σ.symm i', σ.apply_symm_apply i'⟩, ⟨j', rfl⟩⟩
          have hiso_grid : (additiveRookGraph a' 0).IsSignedIso (additiveRookGraph a 0) := by
            rw [additiveRookGraph_def, additiveRookGraph_def]
            exact (signedGridGraph_iso_of_embeddings σ.toEmbedding (Function.Embedding.refl _)
              ha_eq hsupp).1
          have hiso_K := ex_members_completeEquipartite_pos_switchingIso (by omega : 1 ≤ N) x
          change (SimpleGraph.completeEquipartiteGraph N x).toAllPos.IsSwitchingIso
            (additiveRookGraph a' 0) at hiso_K
          right; left
          exact ⟨N, x, by omega, hx,
            hiso.trans (hiso_grid.symm.isSwitchingIso.trans hiso_K.symm)⟩
  tfae_have 3 → 1 := by
    rintro (h1 | ⟨r, x, _, _, h2⟩ | ⟨r, x, y, _, _, _, h3⟩)
    · exact (isBalanced_iff_of_isSwitchingIso h1).mpr (isBalanced_toAllPos _)
    · exact (isBalanced_iff_of_isSwitchingIso h2).mpr (isBalanced_toAllPos _)
    · exact (isBalanced_iff_of_isSwitchingIso h3).mpr (isBalanced_toAllPos _)
  tfae_finish

private lemma isSwitchingIso_neg_iff {V W : Type*} {S₁ : SignedGraph V} {S₂ : SignedGraph W} :
    (-S₁).IsSwitchingIso S₂ ↔ S₁.IsSwitchingIso (-S₂) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hneg := h.neg
    rwa [_root_.neg_neg] at hneg
  · have hneg := h.neg
    rwa [_root_.neg_neg] at hneg

/-- Antibalance characterization for a connected extremal signed graph switching-isomorphic to an
additive rook graph: antibalancedness holds iff the board has at most two nonempty columns iff the
graph is switching-isomorphic to `K₁`, `-K_{x,...,x}` (`r ≥ 2`), or `-H_r(x, y)` (`r ≥ 3`). -/
theorem isAntibalanced_tfae_of_connected_switchingIso_rook {V : Type*}
    {S : SignedGraph V} (hconn : S.ground.Connected) {N : ℕ} (hN : 1 ≤ N)
    {a b : Fin N → ℕ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hiso : S.IsSwitchingIso (additiveRookGraph a b)) :
    List.TFAE
      [IsAntibalanced S,
       nonemptyColCount (additiveMatrix a b) ≤ 2,
       S.IsSwitchingIso (⊤ : SimpleGraph (Fin 1)).toAllPos ∨
         (∃ r x : ℕ, 2 ≤ r ∧ 1 ≤ x ∧
           S.IsSwitchingIso (SimpleGraph.completeEquipartiteGraph r x).toAllNeg) ∨
         (∃ r x y : ℕ, 3 ≤ r ∧ 1 ≤ x ∧ 1 ≤ y ∧
           S.IsSwitchingIso (graphH r x y).toAllNeg)] := by
  have hconn_neg : (-S).ground.Connected := by rwa [SignedGraph.ground_neg]
  have hiso_neg : (-S).IsSwitchingIso (additiveRookGraph b a) :=
    hiso.neg.trans (neg_additiveRookGraph_isSignedIso a b).isSwitchingIso
  have htfae := isBalanced_tfae_of_connected_switchingIso_rook hconn_neg hN hab.symm hiso_neg
  have h12' := htfae.out 1 2
  have h23' := htfae.out 2 3
  have h12 : IsAntibalanced S ↔ nonemptyColCount (additiveMatrix a b) ≤ 2 := by
    rw [isAntibalanced_def, h12', ← transpose_additiveMatrix, nonemptyRowCount_transpose]
  have h23 :
      nonemptyColCount (additiveMatrix a b) ≤ 2 ↔
        S.IsSwitchingIso (⊤ : SimpleGraph (Fin 1)).toAllPos ∨
          (∃ r x : ℕ, 2 ≤ r ∧ 1 ≤ x ∧
            S.IsSwitchingIso (SimpleGraph.completeEquipartiteGraph r x).toAllNeg) ∨
          (∃ r x y : ℕ, 3 ≤ r ∧ 1 ≤ x ∧ 1 ≤ y ∧
            S.IsSwitchingIso (graphH r x y).toAllNeg) := by
    rw [← nonemptyRowCount_transpose, transpose_additiveMatrix, h23']
    have hK1 : (-S).IsSwitchingIso (⊤ : SimpleGraph (Fin 1)).toAllPos ↔
        S.IsSwitchingIso (⊤ : SimpleGraph (Fin 1)).toAllPos := by
      rw [isSwitchingIso_neg_iff, neg_top_fin_one_toAllPos]
    have hKr : ∀ (r x : ℕ),
        (-S).IsSwitchingIso (SimpleGraph.completeEquipartiteGraph r x).toAllPos ↔
          S.IsSwitchingIso (SimpleGraph.completeEquipartiteGraph r x).toAllNeg := fun r x ↦ by
      rw [isSwitchingIso_neg_iff, SignedGraph.neg_toAllPos]
    have hHr : ∀ (r x y : ℕ), (-S).IsSwitchingIso (graphH r x y).toAllPos ↔
        S.IsSwitchingIso (graphH r x y).toAllNeg := fun r x y ↦ by
      rw [isSwitchingIso_neg_iff, SignedGraph.neg_toAllPos]
    simp_rw [hK1, hKr, hHr]
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- If the board of `Rook_N(a, b)` has at least three nonempty rows and at least three nonempty
columns, then any signed graph switching-isomorphic to it is neither balanced nor antibalanced. -/
theorem not_isBalanced_and_not_isAntibalanced_of_three_rows_cols {V : Type*}
    {S : SignedGraph V} {N : ℕ} (hN : 1 ≤ N) {a b : Fin N → ℕ}
    (hiso : S.IsSwitchingIso (additiveRookGraph a b))
    (hr : 3 ≤ nonemptyRowCount (additiveMatrix a b))
    (hc : 3 ≤ nonemptyColCount (additiveMatrix a b)) :
    ¬ IsBalanced S ∧ ¬ IsAntibalanced S := by
  refine ⟨?_, ?_⟩
  · rw [isBalanced_iff_of_isSwitchingIso hiso]
    exact not_isBalanced_of_three_le_nonemptyRowCount hN hr
  · rw [isAntibalanced_def]
    have hiso_neg : (-S).IsSwitchingIso (additiveRookGraph b a) :=
      hiso.neg.trans (neg_additiveRookGraph_isSignedIso a b).isSwitchingIso
    rw [isBalanced_iff_of_isSwitchingIso hiso_neg]
    have hr' : 3 ≤ nonemptyRowCount (additiveMatrix b a) := by
      rwa [← transpose_additiveMatrix, nonemptyRowCount_transpose]
    exact not_isBalanced_of_three_le_nonemptyRowCount hN hr'

/-- Concrete witness `Rook_3((1, 1, 1), 0)` has three nonempty rows and three nonempty columns,
and is neither balanced nor antibalanced. -/
theorem rook_three_one_zero_not_isBalanced_and_not_isAntibalanced :
    let S := additiveRookGraph ![1, 1, 1] (0 : Fin 3 → ℕ)
    nonemptyRowCount (additiveMatrix ![1, 1, 1] (0 : Fin 3 → ℕ)) = 3 ∧
      nonemptyColCount (additiveMatrix ![1, 1, 1] (0 : Fin 3 → ℕ)) = 3 ∧
      ¬ IsBalanced S ∧ ¬ IsAntibalanced S := by
  classical
  intro S
  have hr : nonemptyRowCount (additiveMatrix ![1, 1, 1] (0 : Fin 3 → ℕ)) = 3 := by
    rw [nonemptyRowCount_def]
    have huniv :
        (Finset.univ.filter fun i : Fin 3 ↦
          ∃ j : Fin 3, 0 < additiveMatrix ![1, 1, 1] (0 : Fin 3 → ℕ) i j) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, additiveMatrix_apply,
        Pi.zero_apply, add_zero, iff_true]
      exact ⟨0, by fin_cases i <;> decide⟩
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hc : nonemptyColCount (additiveMatrix ![1, 1, 1] (0 : Fin 3 → ℕ)) = 3 := by
    rw [nonemptyColCount_def]
    have huniv :
        (Finset.univ.filter fun j : Fin 3 ↦
          ∃ i : Fin 3, 0 < additiveMatrix ![1, 1, 1] (0 : Fin 3 → ℕ) i j) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, additiveMatrix_apply,
        Pi.zero_apply, add_zero, iff_true]
      exact ⟨0, by decide⟩
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hnb := not_isBalanced_and_not_isAntibalanced_of_three_rows_cols (by omega : 1 ≤ 3)
    (SignedGraph.IsSwitchingIso.refl S) (by omega) (by omega)
  exact ⟨hr, hc, hnb.1, hnb.2⟩

/-- Concrete witness `Rook_3((1, 0, 0), (0, 1, 0))` has three nonempty rows and three nonempty
columns, and is neither balanced nor antibalanced. -/
theorem rook_three_glued_not_isBalanced_and_not_isAntibalanced :
    let S := additiveRookGraph ![1, 0, 0] ![0, 1, 0]
    nonemptyRowCount (additiveMatrix ![1, 0, 0] ![0, 1, 0]) = 3 ∧
      nonemptyColCount (additiveMatrix ![1, 0, 0] ![0, 1, 0]) = 3 ∧
      ¬ IsBalanced S ∧ ¬ IsAntibalanced S := by
  classical
  intro S
  have hr : nonemptyRowCount (additiveMatrix ![1, 0, 0] ![0, 1, 0]) = 3 := by
    rw [nonemptyRowCount_def]
    have huniv :
        (Finset.univ.filter fun i : Fin 3 ↦
          ∃ j : Fin 3, 0 < additiveMatrix ![1, 0, 0] ![0, 1, 0] i j) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, additiveMatrix_apply, iff_true]
      exact ⟨1, by simp⟩
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hc : nonemptyColCount (additiveMatrix ![1, 0, 0] ![0, 1, 0]) = 3 := by
    rw [nonemptyColCount_def]
    have huniv :
        (Finset.univ.filter fun j : Fin 3 ↦
          ∃ i : Fin 3, 0 < additiveMatrix ![1, 0, 0] ![0, 1, 0] i j) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, additiveMatrix_apply, iff_true]
      exact ⟨0, by simp⟩
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hnb := not_isBalanced_and_not_isAntibalanced_of_three_rows_cols (by omega : 1 ≤ 3)
    (SignedGraph.IsSwitchingIso.refl S) (by omega) (by omega)
  exact ⟨hr, hc, hnb.1, hnb.2⟩

/-- Overlap of the balance and antibalance characterizations: a connected extremal signed graph is
both balanced and antibalanced if and only if it is switching-isomorphic to `K₁` or `K_{x, x}`
for some `x ≥ 1`. -/
theorem isBalanced_and_isAntibalanced_of_connected_switchingIso_rook {V : Type*}
    {S : SignedGraph V} (hconn : S.ground.Connected) {N : ℕ} (hN : 1 ≤ N)
    {a b : Fin N → ℕ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hiso : S.IsSwitchingIso (additiveRookGraph a b)) :
    (IsBalanced S ∧ IsAntibalanced S) ↔
      (S.IsSwitchingIso (⊤ : SimpleGraph (Fin 1)).toAllPos ∨
        ∃ x : ℕ, 1 ≤ x ∧
          S.IsSwitchingIso (SimpleGraph.completeEquipartiteGraph 2 x).toAllPos) := by
  classical
  constructor
  · rintro ⟨hbal, hanti⟩
    have hrow_iff := (isBalanced_tfae_of_connected_switchingIso_rook hconn hN hab hiso).out 1 2
    have hcol_iff :=
      (isAntibalanced_tfae_of_connected_switchingIso_rook hconn hN hab hiso).out 1 2
    have hr : nonemptyRowCount (additiveMatrix a b) ≤ 2 := hrow_iff.mp hbal
    have hc : nonemptyColCount (additiveMatrix a b) ≤ 2 := hcol_iff.mp hanti
    have hN2 : N ≤ 2 := by
      by_cases hb : ∃ j : Fin N, 0 < b j
      · obtain ⟨j₀, hj₀⟩ := hb
        have huniv :
            (Finset.univ.filter fun i : Fin N ↦ ∃ j : Fin N, 0 < additiveMatrix a b i j) =
              Finset.univ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨j₀, by simp [additiveMatrix_apply, Nat.add_pos_right _ hj₀]⟩
        rw [nonemptyRowCount_def, huniv, Finset.card_univ, Fintype.card_fin] at hr
        exact hr
      · push Not at hb
        have hb0 : b = 0 := funext fun j ↦ Nat.eq_zero_of_le_zero (hb j)
        have ha : a ≠ 0 := hab.resolve_right (fun h ↦ h hb0)
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
        have hi₀_pos : 0 < a i₀ := Nat.pos_of_ne_zero hi₀
        have huniv :
            (Finset.univ.filter fun j : Fin N ↦ ∃ i : Fin N, 0 < additiveMatrix a b i j) =
              Finset.univ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨i₀, by simp [additiveMatrix_apply, Nat.add_pos_left hi₀_pos _]⟩
        rw [nonemptyColCount_def, huniv, Finset.card_univ, Fintype.card_fin] at hc
        exact hc
    obtain ⟨e⟩ := hiso.ground_nonempty_iso
    have hconnΓ : (additiveRookGraph a b).ground.Connected :=
      (SimpleGraph.Iso.connected_iff e).mp hconn
    rcases Nat.eq_or_lt_of_le hN2 with hN_eq2 | hN_lt2
    · subst hN_eq2
      right
      exact ⟨rookOrder a b, (one_le_rookOrder_iff a b).mpr hab,
        hiso.trans (isSwitchingIso_completeEquipartite_two_of_rook_two a b)⟩
    · have hN1 : N = 1 := by omega
      subst hN1
      left
      exact hiso.trans (isSwitchingIso_top_fin_one_of_rook_one hconnΓ)
  · rintro (h1 | ⟨x, _, h2⟩)
    · refine ⟨(isBalanced_iff_of_isSwitchingIso h1).mpr (isBalanced_toAllPos _), ?_⟩
      rw [isAntibalanced_def]
      have h1_neg : (-S).IsSwitchingIso (-(⊤ : SimpleGraph (Fin 1)).toAllPos) := h1.neg
      rw [neg_top_fin_one_toAllPos] at h1_neg
      exact (isBalanced_iff_of_isSwitchingIso h1_neg).mpr (isBalanced_toAllPos _)
    · refine ⟨(isBalanced_iff_of_isSwitchingIso h2).mpr (isBalanced_toAllPos _), ?_⟩
      rw [isAntibalanced_def]
      have hbip : (SimpleGraph.completeEquipartiteGraph 2 x).IsBipartite :=
        SimpleGraph.completeEquipartiteGraph_colorable
      have hsw_neg : (-(SimpleGraph.completeEquipartiteGraph 2 x).toAllPos).IsSwitchingIso
          (SimpleGraph.completeEquipartiteGraph 2 x).toAllPos :=
        (SignedGraph.isSwitchingEquiv_neg_of_isBipartite hbip).symm.isSwitchingIso
      have h2_neg : (-S).IsSwitchingIso (SimpleGraph.completeEquipartiteGraph 2 x).toAllPos :=
        h2.neg.trans hsw_neg
      exact (isBalanced_iff_of_isSwitchingIso h2_neg).mpr (isBalanced_toAllPos _)

end BalanceTrichotomy

/-! ### 3. Mojallal's Characterization of Extremal Unsigned Graphs -/

section UnsignedCharacterization

/-- Mojallal's characterization of extremal unsigned simple graphs: `G.energy = 2 τ(G)` holds iff
every connected component of `G` is isomorphic to `K₁`, `K_{x,...,x}` with `r ≥ 2` parts, or
`H_r(x, y)` with `r ≥ 3` and `x, y ≥ 1`. -/
theorem unsigned_energy_eq_two_mul_vertexCoverNum_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.energy = 2 * (G.vertexCoverNum.toNat : ℝ) ↔
      ∀ c : G.ConnectedComponent,
        Nonempty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 1))) ∨
          (∃ r x : ℕ, 2 ≤ r ∧ 1 ≤ x ∧
            Nonempty (c.toSimpleGraph ≃g SimpleGraph.completeEquipartiteGraph r x)) ∨
          (∃ r x y : ℕ, 3 ≤ r ∧ 1 ≤ x ∧ 1 ≤ y ∧
            Nonempty (c.toSimpleGraph ≃g graphH r x y)) := by
  have hcov : G.vertexCoverNum.toNat = G.toAllPos.ground.vertexCoverNum.toNat := rfl
  rw [← signedEnergy_toAllPos G, hcov, signedEnergy_eq_two_mul_vertexCoverNum_iff G.toAllPos]
  constructor
  · intro h c
    obtain ⟨N, hN, a, b, hab, hiso⟩ := h c
    have hconn : (G.toAllPos.induce c.supp).ground.Connected := c.connected_toSimpleGraph
    have hbal : IsBalanced (G.toAllPos.induce c.supp) := by
      rw [SignedGraph.induce_toAllPos]
      exact isBalanced_toAllPos _
    have h13 := (isBalanced_tfae_of_connected_switchingIso_rook hconn hN hab hiso).out 1 3
    rcases h13.mp hbal with hK1 | ⟨r, x, hr, hx, hKr⟩ | ⟨r, x, y, hr, hx, hy, hHr⟩
    · left
      exact hK1.ground_nonempty_iso
    · right; left
      exact ⟨r, x, hr, hx, hKr.ground_nonempty_iso⟩
    · right; right
      exact ⟨r, x, y, hr, hx, hy, hHr.ground_nonempty_iso⟩
  · intro h c
    rcases h c with he | ⟨r, x, hr, hx, ⟨e⟩⟩ | ⟨r, x, y, hr, hx, hy, ⟨e⟩⟩
    · obtain ⟨e⟩ := he
      have hpos : (G.toAllPos.induce c.supp).IsSignedIso (⊤ : SimpleGraph (Fin 1)).toAllPos := by
        rw [SignedGraph.induce_toAllPos]
        exact ⟨SignedGraph.SignedIso.toAllPos e⟩
      have hne : (![1] : Fin 1 → ℕ) ≠ 0 ∨ (![0] : Fin 1 → ℕ) ≠ 0 := Or.inl fun h0 ↦ by
        have hval := congrFun h0 0
        simp at hval
      exact ⟨1, le_rfl, ![1], ![0], hne, hpos.isSwitchingIso.trans ex_members_k1_switchingIso⟩
    · have hpos : (G.toAllPos.induce c.supp).IsSignedIso
          (SimpleGraph.completeEquipartiteGraph r x).toAllPos := by
        rw [SignedGraph.induce_toAllPos]
        exact ⟨SignedGraph.SignedIso.toAllPos e⟩
      let a : Fin r → ℕ := fun i ↦ if i.1 = 0 then x else 0
      have ha : a ≠ 0 := fun h0 ↦ by
        have hval := congrFun h0 ⟨0, by omega⟩
        simp [a] at hval
        omega
      exact ⟨r, by omega, a, 0, Or.inl ha,
        hpos.isSwitchingIso.trans (ex_members_completeEquipartite_pos_switchingIso (by omega) x)⟩
    · have hpos : (G.toAllPos.induce c.supp).IsSignedIso (graphH r x y).toAllPos := by
        rw [SignedGraph.induce_toAllPos]
        exact ⟨SignedGraph.SignedIso.toAllPos e⟩
      let a : Fin r → ℕ := fun i ↦ if i.1 = 0 then x else if i.1 = 1 then y else 0
      have ha : a ≠ 0 := fun h0 ↦ by
        have hval := congrFun h0 ⟨0, by omega⟩
        simp [a] at hval
        omega
      exact ⟨r, by omega, a, 0, Or.inl ha,
        hpos.isSwitchingIso.trans (ex_members_graphH_pos_switchingIso (by omega) x y)⟩

end UnsignedCharacterization

/-! ### 4. Separation Example `K_3 □ K_3` -/

section ExampleK3K3

/-- Signed isomorphism between `K₃.toAllPos.boxProd K₃.toAllNeg` and `Rook_3((1, 1, 1), 0)`. -/
theorem k3_boxProd_signedIso_rook_three_one_zero :
    ((⊤ : SimpleGraph (Fin 3)).toAllPos.boxProd (⊤ : SimpleGraph (Fin 3)).toAllNeg).IsSignedIso
      (additiveRookGraph ![1, 1, 1] (0 : Fin 3 → ℕ)) := by
  have ha : (fun _ : Fin 3 ↦ (1 : ℕ)) = ![1, 1, 1] := by
    funext i
    fin_cases i <;> rfl
  have h := ex_members_boxProd_signedIso 3
  rwa [ha] at h

/-- The vertex cover number of `Rook_3((1, 1, 1), 0)` is `6`. -/
theorem vertexCoverNum_toNat_rook_three_one_zero :
    (additiveRookGraph ![1, 1, 1] (0 : Fin 3 → ℕ)).ground.vertexCoverNum.toNat = 6 := by
  rw [vertexCoverNum_toNat_additiveRookGraph, rookOrder_def]
  simp [Fin.sum_univ_three]

/-- The spectrum multiset of `Rook_3((1, 1, 1), 0)` is `{3, 3, 0, 0, 0, 0, 0, -3, -3}`. -/
theorem spectrumMultiset_rook_three_one_zero :
    (additiveRookGraph ![1, 1, 1] (0 : Fin 3 → ℕ)).spectrumMultiset =
      {(3 : ℝ), 3, 0, 0, 0, 0, 0, -3, -3} := by
  have hcos : ((⊤ : SimpleGraph (Fin 3)).toAllPos.boxProd
      (⊤ : SimpleGraph (Fin 3)).toAllNeg).AreCospectral
      (additiveRookGraph ![1, 1, 1] (0 : Fin 3 → ℕ)) :=
    k3_boxProd_signedIso_rook_three_one_zero.areCospectral
  rw [← (SignedGraph.areCospectral_def _ _).mp hcos, SignedGraph.spectrumMultiset_boxProd]
  have hpos : ((⊤ : SimpleGraph (Fin 3)).toAllPos).spectrumMultiset = {(2 : ℝ), -1, -1} := by
    rw [SignedGraph.spectrumMultiset_def, SignedGraph.charpoly_toAllPos,
      SimpleGraph.charpoly_adjMatrix_top_real, Fintype.card_fin]
    have hcp : (Polynomial.X - Polynomial.C (((3 : ℕ) : ℝ) - 1)) *
        (Polynomial.X + 1) ^ (3 - 1) =
        (Polynomial.X - Polynomial.C (2 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ 2 := by
      norm_num
    have hne : Polynomial.X - Polynomial.C (2 : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hne2 : (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ 2 ≠ 0 :=
      ((Polynomial.monic_X_sub_C (-1 : ℝ)).pow 2).ne_zero
    rw [hcp, Polynomial.roots_mul (mul_ne_zero hne hne2), Polynomial.roots_X_sub_C,
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]
    rfl
  have hneg : ((⊤ : SimpleGraph (Fin 3)).toAllNeg).spectrumMultiset = {(-2 : ℝ), 1, 1} := by
    rw [← SignedGraph.neg_toAllPos, SignedGraph.spectrumMultiset_neg, hpos]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
    norm_num
  rw [hpos, hneg]
  change ((((2 : ℝ) ::ₘ (-1 : ℝ) ::ₘ (-1 : ℝ) ::ₘ 0) ×ˢ
      ((-2 : ℝ) ::ₘ (1 : ℝ) ::ₘ (1 : ℝ) ::ₘ 0)).map (fun p ↦ p.1 + p.2)) = _
  simp only [Multiset.cons_product, Multiset.zero_product, Multiset.map_cons, Multiset.map_zero,
    Multiset.cons_add, Multiset.zero_add, Multiset.insert_eq_cons]
  norm_num
  simp only [← Multiset.singleton_add]
  ac_rfl

/-- The signed energy of `Rook_3((1, 1, 1), 0)` is `12`. -/
theorem signedEnergy_rook_three_one_zero :
    signedEnergy (additiveRookGraph ![1, 1, 1] (0 : Fin 3 → ℕ)) = 12 := by
  rw [signedEnergy_eq_sum_abs_roots_charpoly, spectrumMultiset_rook_three_one_zero]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton]
  norm_num

/-- The spectrum multiset of `K₃ □ K₃` is `{4, 1, 1, 1, 1, -2, -2, -2, -2}`. -/
theorem spectrumMultiset_k3_boxProd_k3 :
    ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).spectrumMultiset =
      {(4 : ℝ), 1, 1, 1, 1, -2, -2, -2, -2} := by
  rw [SimpleGraph.spectrumMultiset_def,
    SimpleGraph.charpoly_adjMatrix_boxProd_top_fin (by omega : 1 ≤ 3)]
  let p₁ : ℝ[X] := Polynomial.X - Polynomial.C 4
  let p₂ : ℝ[X] := (Polynomial.X - Polynomial.C 1) ^ 4
  let p₃ : ℝ[X] := (Polynomial.X - Polynomial.C (-2 : ℝ)) ^ 4
  have hp₁ : p₁ ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hp₂ : p₂ ≠ 0 := ((Polynomial.monic_X_sub_C _).pow _).ne_zero
  have hp₃ : p₃ ≠ 0 := ((Polynomial.monic_X_sub_C _).pow _).ne_zero
  have hcp : (Polynomial.X - Polynomial.C (2 * ((3 : ℕ) : ℝ) - 2)) *
      (Polynomial.X - Polynomial.C (((3 : ℕ) : ℝ) - 2)) ^ (2 * (3 - 1)) *
      (Polynomial.X + 2) ^ ((3 - 1) ^ 2) = p₁ * p₂ * p₃ := by
    norm_num
    simp only [p₁, p₂, p₃, map_neg, map_one, map_ofNat, sub_neg_eq_add]
  rw [hcp, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hp₁ hp₂) hp₃),
    Polynomial.roots_mul (mul_ne_zero hp₁ hp₂)]
  simp only [p₁, p₂, p₃, Polynomial.roots_X_sub_C, Polynomial.roots_pow, Multiset.nsmul_singleton]
  rfl

/-- Separation witness `Rook_3((1, 1, 1), 0)`: the signed graph attains equality
`ℰ(Γ) = 12 = 2 τ(Γ)` while its underlying simple graph `K₃ □ K₃` has energy `16 > 2 τ(K₃ □ K₃)`
and `Γ` is neither balanced nor antibalanced. -/
theorem rook_three_one_zero_counterexample :
    let Γ := additiveRookGraph ![1, 1, 1] (0 : Fin 3 → ℕ)
    Γ.ground.vertexCoverNum.toNat = 6 ∧
      Γ.spectrumMultiset = {(3 : ℝ), 3, 0, 0, 0, 0, 0, -3, -3} ∧
      signedEnergy Γ = 12 ∧
      signedEnergy Γ = 2 * (Γ.ground.vertexCoverNum.toNat : ℝ) ∧
      (∀ [DecidableRel Γ.ground.Adj],
        Γ.ground.energy = 16 ∧ 2 * (Γ.ground.vertexCoverNum.toNat : ℝ) < Γ.ground.energy) ∧
      ¬ IsBalanced Γ ∧ ¬ IsAntibalanced Γ := by
  intro Γ
  have hτ : Γ.ground.vertexCoverNum.toNat = 6 := vertexCoverNum_toNat_rook_three_one_zero
  have hspec : Γ.spectrumMultiset = {(3 : ℝ), 3, 0, 0, 0, 0, 0, -3, -3} :=
    spectrumMultiset_rook_three_one_zero
  have hE : signedEnergy Γ = 12 := signedEnergy_rook_three_one_zero
  have hEq : signedEnergy Γ = 2 * (Γ.ground.vertexCoverNum.toNat : ℝ) := by
    rw [hE, hτ]
    norm_num
  have hnb := rook_three_one_zero_not_isBalanced_and_not_isAntibalanced
  refine ⟨hτ, hspec, hE, hEq, ?_, hnb.2.2.1, hnb.2.2.2⟩
  intro _
  obtain ⟨φ⟩ := k3_boxProd_signedIso_rook_three_one_zero
  let e : ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))) ≃g Γ.ground := φ.toIso
  have hE16 : Γ.ground.energy = 16 :=
    e.energy_eq.symm.trans SimpleGraph.energy_boxProd_top_fin_three
  refine ⟨hE16, ?_⟩
  rw [hE16, hτ]
  norm_num

end ExampleK3K3

/-! ### 5. Failure of the Bound for Complex Unit Gain Graphs -/

section ExampleUnitGain

/-- Explicit matrix of `k3CycleGain.adjMatrix` on `Fin 3`. -/
theorem k3CycleGain_adjMatrix_eq :
    SimpleGraph.k3CycleGain.adjMatrix =
      Matrix.of ![![(0 : ℂ), Complex.I, -Complex.I],
        ![-Complex.I, 0, Complex.I], ![Complex.I, -Complex.I, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SimpleGraph.UnitGain.adjMatrix_apply, SimpleGraph.k3CycleGain_apply]

/-- Determinant formula `det (1 - c • A(Ψ)) = 1 - 3 * c^2` for `k3CycleGain`. -/
theorem det_one_sub_smul_k3CycleGain_adjMatrix (c : ℂ) :
    (1 - c • SimpleGraph.k3CycleGain.adjMatrix).det = 1 - 3 * c ^ 2 := by
  rw [k3CycleGain_adjMatrix_eq, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Characteristic polynomial of `k3CycleGain.adjMatrix` is `X^3 - 3 * X`. -/
theorem charpoly_k3CycleGain_adjMatrix :
    SimpleGraph.k3CycleGain.adjMatrix.charpoly = Polynomial.X ^ 3 - 3 * Polynomial.X := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, k3CycleGain_adjMatrix_eq]
  norm_num
  have hI2 : Polynomial.C Complex.I ^ 2 = (-1 : ℂ[X]) := by
    rw [sq, ← map_mul, Complex.I_mul_I, map_neg, map_one]
  ring_nf
  rw [hI2]
  ring

/-- The three eigenvalues of `k3CycleGain.adjMatrix` form the multiset `{√3, 0, -√3}`. -/
theorem eigenvalues_k3CycleGain_adjMatrix :
    Finset.univ.val.map SimpleGraph.k3CycleGain.isHermitian_adjMatrix.eigenvalues =
      {Real.sqrt 3, 0, -Real.sqrt 3} := by
  let hH := SimpleGraph.k3CycleGain.isHermitian_adjMatrix
  have hdet : ∀ c : ℂ,
      ∏ j : Fin 3, (1 - c * (hH.eigenvalues j : ℂ)) = 1 - 3 * c ^ 2 := fun c ↦
    (hH.det_one_sub_smul c).symm.trans (det_one_sub_smul_k3CycleGain_adjMatrix c)
  have hsqrt3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hinv : ((Real.sqrt 3 : ℂ)⁻¹) ^ 2 = (3 : ℂ)⁻¹ := by
    rw [inv_pow, hsq3]
  have hex_pos : ∃ j₁ : Fin 3, hH.eigenvalues j₁ = Real.sqrt 3 := by
    have h0 := hdet ((Real.sqrt 3 : ℂ)⁻¹)
    have hrhs : 1 - 3 * ((Real.sqrt 3 : ℂ)⁻¹) ^ 2 = 0 := by
      rw [hinv]
      norm_num
    rw [hrhs, Finset.prod_eq_zero_iff] at h0
    obtain ⟨j₁, _, hj₁⟩ := h0
    refine ⟨j₁, ?_⟩
    have heq : (hH.eigenvalues j₁ : ℂ) = Real.sqrt 3 := by
      have h1 : (Real.sqrt 3 : ℂ)⁻¹ * (hH.eigenvalues j₁ : ℂ) = 1 := (sub_eq_zero.mp hj₁).symm
      calc (hH.eigenvalues j₁ : ℂ)
          = (Real.sqrt 3 : ℂ) * ((Real.sqrt 3 : ℂ)⁻¹ * (hH.eigenvalues j₁ : ℂ)) := by
            field_simp
        _ = Real.sqrt 3 := by rw [h1, mul_one]
    exact Complex.ofReal_injective heq
  have hex_neg : ∃ j₂ : Fin 3, hH.eigenvalues j₂ = -Real.sqrt 3 := by
    have h0 := hdet (-((Real.sqrt 3 : ℂ)⁻¹))
    have hrhs : 1 - 3 * (-((Real.sqrt 3 : ℂ)⁻¹)) ^ 2 = 0 := by
      rw [neg_sq, hinv]
      norm_num
    rw [hrhs, Finset.prod_eq_zero_iff] at h0
    obtain ⟨j₂, _, hj₂⟩ := h0
    refine ⟨j₂, ?_⟩
    have heq : (hH.eigenvalues j₂ : ℂ) = ((-Real.sqrt 3 : ℝ) : ℂ) := by
      have h1 : -((Real.sqrt 3 : ℂ)⁻¹) * (hH.eigenvalues j₂ : ℂ) = 1 :=
        (sub_eq_zero.mp hj₂).symm
      rw [Complex.ofReal_neg]
      calc (hH.eigenvalues j₂ : ℂ)
          = -(Real.sqrt 3 : ℂ) * (-((Real.sqrt 3 : ℂ)⁻¹) * (hH.eigenvalues j₂ : ℂ)) := by
            field_simp
        _ = -(Real.sqrt 3 : ℂ) := by rw [h1, mul_one]
    exact Complex.ofReal_injective heq
  obtain ⟨j₁, hj₁⟩ := hex_pos
  obtain ⟨j₂, hj₂⟩ := hex_neg
  have hj₁₂ : j₁ ≠ j₂ := by
    intro h
    rw [h, hj₂] at hj₁
    have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hj₃_ex : ∃ j₃ : Fin 3, j₃ ≠ j₁ ∧ j₃ ≠ j₂ := by
    fin_cases j₁ <;> fin_cases j₂ <;> first | exact absurd rfl hj₁₂ | decide
  obtain ⟨j₃, hj₃₁, hj₃₂⟩ := hj₃_ex
  have huniv : (Finset.univ : Finset (Fin 3)) = {j₁, j₂, j₃} := by
    fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;> first
      | exact absurd rfl hj₁₂ | exact absurd rfl hj₃₁ | exact absurd rfl hj₃₂ | decide
  have htr : ∑ j : Fin 3, hH.eigenvalues j = 0 := by
    have hpow := hH.trace_pow_eq_sum_eigenvalues_pow 1
    simp only [pow_one] at hpow
    have htr0 : SimpleGraph.k3CycleGain.adjMatrix.trace = 0 := by
      rw [k3CycleGain_adjMatrix_eq, Matrix.trace]
      simp [Fin.sum_univ_three]
    have hsum_c : (↑(∑ j : Fin 3, hH.eigenvalues j) : ℂ) = 0 := by
      push_cast
      exact hpow.symm.trans htr0
    exact Complex.ofReal_injective (by simpa using hsum_c)
  have hj₃_val : hH.eigenvalues j₃ = 0 := by
    have hsum : ∑ j : Fin 3, hH.eigenvalues j =
        hH.eigenvalues j₁ + hH.eigenvalues j₂ + hH.eigenvalues j₃ := by
      rw [huniv, Finset.sum_insert (by simp [hj₁₂, hj₃₁.symm]),
        Finset.sum_insert (by simp [hj₃₂.symm]), Finset.sum_singleton]
      ring
    rw [hsum, hj₁, hj₂] at htr
    linarith
  have hval : (Finset.univ : Finset (Fin 3)).val = j₁ ::ₘ j₂ ::ₘ {j₃} := by
    rw [huniv, Finset.insert_val_of_notMem (by simp [hj₁₂, hj₃₁.symm]),
      Finset.insert_val_of_notMem (by simp [hj₃₂.symm]), Finset.singleton_val]
  change Finset.univ.val.map hH.eigenvalues = _
  rw [hval]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    hj₁, hj₂, hj₃_val]
  simp only [← Multiset.singleton_add]
  ac_rfl

/-- The sum of absolute values of eigenvalues of `k3CycleGain.adjMatrix` is `2 * √3`. -/
theorem sum_abs_eigenvalues_k3CycleGain :
    ∑ i : Fin 3, |SimpleGraph.k3CycleGain.isHermitian_adjMatrix.eigenvalues i| =
      2 * Real.sqrt 3 := by
  have hsum : ∑ i : Fin 3, |SimpleGraph.k3CycleGain.isHermitian_adjMatrix.eigenvalues i| =
      ((Finset.univ.val.map SimpleGraph.k3CycleGain.isHermitian_adjMatrix.eigenvalues).map
        abs).sum := by
    rw [Multiset.map_map, Finset.sum_eq_multiset_sum]
    rfl
  rw [hsum, eigenvalues_k3CycleGain_adjMatrix]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, abs_zero, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg 3)]
  ring

/-- The vertex cover number of `K₃ = ⊤ : SimpleGraph (Fin 3)` is `2`. -/
theorem vertexCoverNum_toNat_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).vertexCoverNum.toNat = 2 := by
  rw [← SimpleGraph.completeGraph_eq_top, SimpleGraph.vertexCoverNum_top]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat,
    ENat.toNat_eq_iff_eq_natCast]
  decide

/-- Complex unit gain counterexample on `K₃`: `k3CycleGain` has characteristic polynomial
`X^3 - 3 * X`, Hermitian adjacency energy `2 * √3`, and strictly violates `2 * τ(K₃) ≤ ℰ(Ψ)`
since `2 * √3 < 4 = 2 * τ(K₃)`. -/
theorem k3CycleGain_counterexample :
    SimpleGraph.k3CycleGain.adjMatrix.charpoly = Polynomial.X ^ 3 - 3 * Polynomial.X ∧
      ∑ i : Fin 3, |SimpleGraph.k3CycleGain.isHermitian_adjMatrix.eigenvalues i| =
        2 * Real.sqrt 3 ∧
      (⊤ : SimpleGraph (Fin 3)).vertexCoverNum.toNat = 2 ∧
      ∑ i : Fin 3, |SimpleGraph.k3CycleGain.isHermitian_adjMatrix.eigenvalues i| <
        2 * ((⊤ : SimpleGraph (Fin 3)).vertexCoverNum.toNat : ℝ) := by
  refine ⟨charpoly_k3CycleGain_adjMatrix, sum_abs_eigenvalues_k3CycleGain,
    vertexCoverNum_toNat_top_fin_three, ?_⟩
  rw [sum_abs_eigenvalues_k3CycleGain, vertexCoverNum_toNat_top_fin_three]
  norm_num
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]

end ExampleUnitGain

end Papers.arxiv_2610_24146
