module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxu Zhong, Yong Lu, "Sufficient
   conditions for fractional $k$-factor-critical graphs with minimum degree to be
   $k$-factor-critical", arXiv:2605.27173, https://arxiv.org/abs/2605.27173. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_27173/README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
public import Papers.arxiv_2605_27173.ExtremalEdgeBounds

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Perron Eigenvector Symmetry and Spectral Radius Inequalities for Clique-Union Joins

This module develops the Perron–Frobenius symmetry and Rayleigh-quotient spectral bounds for
clique-union joins `SimpleGraph.joinCliqueUnion` used in Zhong and Lu (`arXiv:2605.27173`,
Sections 1 and 2):

- **Clique symmetry of the Perron vector**: `perronVec_joinCliqueUnion_inl_eq` and
  `perronVec_joinCliqueUnion_inr_eq` show that the canonical unit positive Perron eigenvector
  `Matrix.perronVec ((joinCliqueUnion s ns).adjMatrix ℝ)` is constant on the join center $K_s$
  and constant on each clique $K_{n_i}$, yielding the reduced eigenvalue equations
  (`perron_joinCliqueUnion_eq_left`, `perron_joinCliqueUnion_eq_right`) and monotonicity
  `perronRightVal s ns j ≤ perronRightVal s ns i` whenever `1 ≤ ns j ≤ ns i`.
- **Clique lower bound**: `lt_adjSpectralRadius_joinCliqueUnion_of_clique` proves
  `(s + ns i - 1 : ℝ) < (joinCliqueUnion s ns).adjSpectralRadius` whenever another clique is
  nonempty, in particular `n - δ + k - 4 < (extremalCriticalGraph n δ k).adjSpectralRadius`.
- **Lemmas 2.3 and 2.4**: `adjSpectralRadius_joinCliqueUnion_lt_one` and
  `adjSpectralRadius_joinCliqueUnion_lt_joinCliqueWithTriangle` (together with non-strict `≤`
  and equality-characterization `↔` corollaries) prove that shifting excess vertices from
  $K_{n_2}, \dots, K_{n_t}$ into $K_{n_1}$ strictly increases the adjacency spectral radius.

## Main declarations

- `isoJoinCliqueUnionOfPart`, `perronLeftVal`, `perronRightVal`,
  `perronVec_joinCliqueUnion_inl`, `perronVec_joinCliqueUnion_inr`,
  `perronLeftVal_pos`, `perronRightVal_pos`, `perron_joinCliqueUnion_eq_left`,
  `perron_joinCliqueUnion_eq_right`, `perronRightVal_le_of_le`.
- `lt_adjSpectralRadius_joinCliqueUnion_of_clique`,
  `sub_lt_adjSpectralRadius_extremalCriticalGraph`.
- `adjSpectralRadius_joinCliqueUnion_lt_joinCliqueWithTriangle` (Lemma 2.4),
  `adjSpectralRadius_joinCliqueUnion_le_joinCliqueWithTriangle`,
  `adjSpectralRadius_joinCliqueUnion_eq_joinCliqueWithTriangle_iff`,
  `adjSpectralRadius_joinCliqueUnion_lt_one` (Lemma 2.3).

## Source correspondence

Corresponds to `fractional.tex` (`arXiv:2605.27173`):
- `\label{le:2.3.}`: `adjSpectralRadius_joinCliqueUnion_lt_one`.
- `\label{le:2.4.}`: `adjSpectralRadius_joinCliqueUnion_lt_joinCliqueWithTriangle`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_27173

open SimpleGraph Matrix

/-! ### Helper: Graph Isomorphism from Fiber Cardinalities -/

section FiberIso

/-- A finite simple graph `G` on `V` whose adjacency is characterized by a partition map
`part : V → Option ι` (where `none` is a universal clique of size `s` and `some i` is a clique
of size `ns i` with no edges between distinct `some i ≠ some j`) is isomorphic to
`joinCliqueUnion s ns`. -/
noncomputable def isoJoinCliqueUnionOfPart {V ι : Type*} [Fintype V]
    [DecidableEq ι] (G : SimpleGraph V) (s : ℕ) (ns : ι → ℕ)
    (part : V → Option ι)
    (hadj : ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ (part u = none ∨ part v = none ∨ part u = part v))
    (hcard_none : Fintype.card {v : V // part v = none} = s)
    (hcard_some : ∀ i : ι, Fintype.card {v : V // part v = some i} = ns i) :
    G ≃g joinCliqueUnion s ns := by
  let mkSplit : ∀ (v : V) (o : Option ι), part v = o →
      {v : V // part v = none} ⊕ Σ i : ι, {v : V // part v = some i} :=
    fun v o ↦ Option.rec (motive := fun o' ↦ part v = o' →
      {v : V // part v = none} ⊕ Σ i : ι, {v : V // part v = some i})
      (fun h ↦ .inl ⟨v, h⟩) (fun i h ↦ .inr ⟨i, ⟨v, h⟩⟩) o
  let eSplit : V ≃ {v : V // part v = none} ⊕ Σ i : ι, {v : V // part v = some i} :=
    { toFun := fun v ↦ mkSplit v (part v) rfl
      invFun := fun y ↦
        match y with
        | .inl ⟨v, _⟩ => v
        | .inr ⟨_, ⟨v, _⟩⟩ => v
      left_inv := fun v ↦ by
        have h : ∀ (o : Option ι) (ho : part v = o),
            (match mkSplit v o ho with
            | .inl ⟨w, _⟩ => w
            | .inr ⟨_, ⟨w, _⟩⟩ => w) = v := by
          rintro (_ | i) ho <;> rfl
        exact h (part v) rfl
      right_inv := fun y ↦ by
        rcases y with ⟨v, hv⟩ | ⟨i, ⟨v, hv⟩⟩
        · have h : ∀ (o : Option ι) (ho : part v = o) (ho' : o = none),
              mkSplit v o ho = .inl ⟨v, ho.trans ho'⟩ := by
            rintro (_ | j) ho ho'
            · rfl
            · cases ho'
          exact h (part v) rfl hv
        · have h : ∀ (o : Option ι) (ho : part v = o) (ho' : o = some i),
              mkSplit v o ho = .inr ⟨i, ⟨v, ho.trans ho'⟩⟩ := by
            rintro (_ | j) ho ho'
            · cases ho'
            · cases ho'
              rfl
          exact h (part v) rfl hv }
  let eVerts : V ≃ Fin s ⊕ Σ i : ι, Fin (ns i) :=
    eSplit.trans (Equiv.sumCongr (Fintype.equivFinOfCardEq hcard_none)
      (Equiv.sigmaCongrRight fun i ↦ Fintype.equivFinOfCardEq (hcard_some i)))
  have hpart_none : ∀ u : Fin s, part (eVerts.symm (.inl u)) = none := fun u ↦
    ((Fintype.equivFinOfCardEq hcard_none).symm u).2
  have hpart_some : ∀ (i : ι) (x : Fin (ns i)), part (eVerts.symm (.inr ⟨i, x⟩)) = some i :=
    fun i x ↦ ((Fintype.equivFinOfCardEq (hcard_some i)).symm x).2
  refine
    { toEquiv := eVerts
      map_rel_iff' := by
        intro a b
        have ha : a = eVerts.symm (eVerts a) := (eVerts.symm_apply_apply a).symm
        have hb : b = eVerts.symm (eVerts b) := (eVerts.symm_apply_apply b).symm
        rw [hadj]
        generalize hx : eVerts a = x
        generalize hy : eVerts b = y
        rw [hx] at ha
        rw [hy] at hb
        have hne_iff : a ≠ b ↔ x ≠ y := by
          rw [ha, hb]
          exact eVerts.symm.injective.ne_iff
        rw [hne_iff, ha, hb]
        rcases x with u₁ | ⟨i₁, x₁⟩ <;> rcases y with u₂ | ⟨i₂, x₂⟩
        · simp [hpart_none]
        · simp [hpart_none, hpart_some]
        · simp [hpart_none, hpart_some]
        · simp [hpart_some] }

end FiberIso

/-! ### Perron Eigenvector Symmetry and Eigenvalue Equations for `joinCliqueUnion` -/

section PerronSymmetry

/-- Graph automorphism of `joinCliqueUnion s ns` swapping two vertices in the join center
`Fin s`. -/
def joinCliqueUnionSwapLeft {ι : Type*} (s : ℕ) (ns : ι → ℕ) (u₁ u₂ : Fin s) :
    joinCliqueUnion s ns ≃g joinCliqueUnion s ns where
  toEquiv := Equiv.sumCongr (Equiv.swap u₁ u₂) (Equiv.refl _)
  map_rel_iff' := by
    rintro (a | ⟨i, a⟩) (b | ⟨j, b⟩) <;> simp

/-- Graph automorphism of `joinCliqueUnion s ns` swapping two vertices inside the `i`-th clique. -/
def joinCliqueUnionSwapRight {ι : Type*} [DecidableEq ι] (s : ℕ) (ns : ι → ℕ)
    (i : ι) (x₁ x₂ : Fin (ns i)) :
    joinCliqueUnion s ns ≃g joinCliqueUnion s ns where
  toEquiv := Equiv.sumCongr (Equiv.refl _)
    { toFun := fun ⟨j, y⟩ ↦ if h : j = i then ⟨i, Equiv.swap x₁ x₂ (h ▸ y)⟩ else ⟨j, y⟩
      invFun := fun ⟨j, y⟩ ↦ if h : j = i then ⟨i, Equiv.swap x₁ x₂ (h ▸ y)⟩ else ⟨j, y⟩
      left_inv := fun ⟨j, y⟩ ↦ by
        dsimp only
        by_cases h : j = i
        · subst h
          have h1 : (if h' : j = j then (⟨j, Equiv.swap x₁ x₂ (h' ▸ y)⟩ : Σ r : ι, Fin (ns r))
              else ⟨j, y⟩) = ⟨j, Equiv.swap x₁ x₂ y⟩ := by simp
          rw [h1]
          have h2 : (if h' : (⟨j, Equiv.swap x₁ x₂ y⟩ : Σ r : ι, Fin (ns r)).1 = j then
              (⟨j, Equiv.swap x₁ x₂ (h' ▸ Equiv.swap x₁ x₂ y)⟩ : Σ r : ι, Fin (ns r))
              else ⟨j, Equiv.swap x₁ x₂ y⟩) = ⟨j, Equiv.swap x₁ x₂ (Equiv.swap x₁ x₂ y)⟩ := by
            simp
          rw [h2, Equiv.swap_apply_self]
        · simp [h]
      right_inv := fun ⟨j, y⟩ ↦ by
        dsimp only
        by_cases h : j = i
        · subst h
          have h1 : (if h' : j = j then (⟨j, Equiv.swap x₁ x₂ (h' ▸ y)⟩ : Σ r : ι, Fin (ns r))
              else ⟨j, y⟩) = ⟨j, Equiv.swap x₁ x₂ y⟩ := by simp
          rw [h1]
          have h2 : (if h' : (⟨j, Equiv.swap x₁ x₂ y⟩ : Σ r : ι, Fin (ns r)).1 = j then
              (⟨j, Equiv.swap x₁ x₂ (h' ▸ Equiv.swap x₁ x₂ y)⟩ : Σ r : ι, Fin (ns r))
              else ⟨j, Equiv.swap x₁ x₂ y⟩) = ⟨j, Equiv.swap x₁ x₂ (Equiv.swap x₁ x₂ y)⟩ := by
            simp
          rw [h2, Equiv.swap_apply_self]
        · simp [h] }
  map_rel_iff' := by
    rintro (a | ⟨i₁, a⟩) (b | ⟨i₂, b⟩)
    · simp
    · simp
    · simp
    · simp only [Equiv.sumCongr_apply, Sum.map_inr]
      by_cases h₁ : i₁ = i <;> by_cases h₂ : i₂ = i
      · subst h₁ h₂
        simp
      · subst h₁
        simp [h₂, Ne.symm h₂]
      · subst h₂
        simp [h₁]
      · simp [h₁, h₂]

private lemma adjMatrix_mulVec_comp_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : W → ℝ) :
    G.adjMatrix ℝ *ᵥ (v ∘ e) = (H.adjMatrix ℝ *ᵥ v) ∘ e := by
  ext u
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, adjMatrix_apply]
  refine Fintype.sum_equiv e.toEquiv _ _ fun w ↦ ?_
  by_cases hadj : G.Adj u w
  · have hadj' : H.Adj (e u) (e w) := e.map_rel_iff.mpr hadj
    simp [hadj, hadj']
  · have hadj' : ¬ H.Adj (e u) (e w) := fun h ↦ hadj (e.map_rel_iff.mp h)
    simp [hadj, hadj']

/-- Any graph automorphism `e : G ≃g G` of a connected simple graph preserves the canonical
unit positive Perron eigenvector `Matrix.perronVec (G.adjMatrix ℝ)`. -/
theorem perronVec_adjMatrix_comp_iso {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (e : G ≃g G) (u : V) :
    Matrix.perronVec (G.adjMatrix ℝ) (e u) = Matrix.perronVec (G.adjMatrix ℝ) u := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · exact congrArg _ (Subsingleton.elim (e u) u)
  · have hirr : (G.adjMatrix ℝ).IsIrreducible := hG.isIrreducible_adjMatrix
    let v : V → ℝ := Matrix.perronVec (G.adjMatrix ℝ)
    have hv_pos : ∀ x, 0 < v x := Matrix.perronVec_pos hirr
    have hv_norm : v ⬝ᵥ v = 1 := Matrix.perronVec_dotProduct_self hirr
    have hv_eig : G.adjMatrix ℝ *ᵥ v = Matrix.perronRoot (G.adjMatrix ℝ) • v :=
      Matrix.mulVec_perronVec hirr
    have hve_nn : 0 ≤ v ∘ e := fun x ↦ (hv_pos (e x)).le
    have hve_norm : (v ∘ e) ⬝ᵥ (v ∘ e) = 1 := by
      simpa [dotProduct] using (Fintype.sum_equiv e.toEquiv (fun x ↦ v (e x) * v (e x))
        (fun y ↦ v y * v y) fun _ ↦ rfl).trans hv_norm
    have hve_eig : G.adjMatrix ℝ *ᵥ (v ∘ e) = Matrix.perronRoot (G.adjMatrix ℝ) • (v ∘ e) := by
      rw [adjMatrix_mulVec_comp_iso e v, hv_eig]
      rfl
    have heq : v ∘ e = v :=
      Matrix.eq_perronVec_of_mulVec_eq_of_nonneg_norm hirr hve_nn hve_norm hve_eig
    exact congrFun heq u

/-- `Matrix.perronVec ((joinCliqueUnion s ns).adjMatrix ℝ)` is constant on the join center `Fin s`.
-/
theorem perronVec_joinCliqueUnion_inl_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} (hs : 1 ≤ s) (ns : ι → ℕ) (u₁ u₂ : Fin s) :
    Matrix.perronVec ((joinCliqueUnion s ns).adjMatrix ℝ) (.inl u₁) =
      Matrix.perronVec ((joinCliqueUnion s ns).adjMatrix ℝ) (.inl u₂) := by
  have hconn := connected_joinCliqueUnion hs ns
  have h := perronVec_adjMatrix_comp_iso hconn (joinCliqueUnionSwapLeft s ns u₁ u₂) (.inl u₂)
  have heval : joinCliqueUnionSwapLeft s ns u₁ u₂ (.inl u₂) = .inl u₁ := by
    simp [joinCliqueUnionSwapLeft]
  rwa [heval] at h

/-- `Matrix.perronVec ((joinCliqueUnion s ns).adjMatrix ℝ)` is constant on each clique `i`. -/
theorem perronVec_joinCliqueUnion_inr_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} (hs : 1 ≤ s) (ns : ι → ℕ) (i : ι) (x₁ x₂ : Fin (ns i)) :
    Matrix.perronVec ((joinCliqueUnion s ns).adjMatrix ℝ) (.inr ⟨i, x₁⟩) =
      Matrix.perronVec ((joinCliqueUnion s ns).adjMatrix ℝ) (.inr ⟨i, x₂⟩) := by
  have hconn := connected_joinCliqueUnion hs ns
  have h := perronVec_adjMatrix_comp_iso hconn (joinCliqueUnionSwapRight s ns i x₁ x₂)
    (.inr ⟨i, x₂⟩)
  have heval : joinCliqueUnionSwapRight s ns i x₁ x₂ (.inr ⟨i, x₂⟩) = .inr ⟨i, x₁⟩ := by
    simp [joinCliqueUnionSwapRight]
  rwa [heval] at h

/-- Common Perron-vector entry on the join center `Fin s` of `joinCliqueUnion s ns`. -/
noncomputable def perronLeftVal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) (ns : ι → ℕ) : ℝ :=
  if hs : 0 < s then
    Matrix.perronVec ((joinCliqueUnion s ns).adjMatrix ℝ) (.inl ⟨0, hs⟩)
  else 0

/-- Definitional unfolding of `perronLeftVal`. -/
theorem perronLeftVal_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) (ns : ι → ℕ) :
    perronLeftVal s ns =
      if hs : 0 < s then
        Matrix.perronVec ((joinCliqueUnion s ns).adjMatrix ℝ) (.inl ⟨0, hs⟩)
      else 0 := rfl

/-- Common Perron-vector entry on the `i`-th clique of `joinCliqueUnion s ns`. -/
noncomputable def perronRightVal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) (ns : ι → ℕ) (i : ι) : ℝ :=
  if hi : 0 < ns i then
    Matrix.perronVec ((joinCliqueUnion s ns).adjMatrix ℝ) (.inr ⟨i, ⟨0, hi⟩⟩)
  else 0

/-- Definitional unfolding of `perronRightVal`. -/
theorem perronRightVal_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) (ns : ι → ℕ) (i : ι) :
    perronRightVal s ns i =
      if hi : 0 < ns i then
        Matrix.perronVec ((joinCliqueUnion s ns).adjMatrix ℝ) (.inr ⟨i, ⟨0, hi⟩⟩)
      else 0 := rfl

theorem perronVec_joinCliqueUnion_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} (hs : 1 ≤ s) (ns : ι → ℕ) (u : Fin s) :
    Matrix.perronVec ((joinCliqueUnion s ns).adjMatrix ℝ) (.inl u) = perronLeftVal s ns := by
  simp only [perronLeftVal, show 0 < s by omega, ↓reduceDIte]
  exact perronVec_joinCliqueUnion_inl_eq hs ns u ⟨0, by omega⟩

theorem perronVec_joinCliqueUnion_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} (hs : 1 ≤ s) (ns : ι → ℕ) (i : ι) (x : Fin (ns i)) :
    Matrix.perronVec ((joinCliqueUnion s ns).adjMatrix ℝ) (.inr ⟨i, x⟩) =
      perronRightVal s ns i := by
  simp only [perronRightVal, show 0 < ns i from Nat.pos_of_ne_zero (Fin.pos x).ne', ↓reduceDIte]
  exact perronVec_joinCliqueUnion_inr_eq hs ns i x ⟨0, Fin.pos x⟩

theorem perronLeftVal_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} (hs : 1 ≤ s) {ns : ι → ℕ} (hsum : 1 ≤ ∑ i : ι, ns i) :
    0 < perronLeftVal s ns := by
  have : Nontrivial (Fin s ⊕ Σ i : ι, Fin (ns i)) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_sum, Fintype.card_fin,
      card_cliqueUnion_verts]
    omega
  have hirr := (connected_joinCliqueUnion hs ns).isIrreducible_adjMatrix
  simp only [perronLeftVal, show 0 < s by omega, ↓reduceDIte]
  exact Matrix.perronVec_pos hirr _

theorem perronRightVal_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} (hs : 1 ≤ s) {ns : ι → ℕ} {i : ι} (hi : 1 ≤ ns i) :
    0 < perronRightVal s ns i := by
  have hsum : 1 ≤ ∑ j : ι, ns j :=
    hi.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have : Nontrivial (Fin s ⊕ Σ j : ι, Fin (ns j)) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_sum, Fintype.card_fin,
      card_cliqueUnion_verts]
    omega
  have hirr := (connected_joinCliqueUnion hs ns).isIrreducible_adjMatrix
  simp only [perronRightVal, show 0 < ns i by omega, ↓reduceDIte]
  exact Matrix.perronVec_pos hirr _

theorem perronRoot_adjMatrix_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix.perronRoot (G.adjMatrix ℝ) = G.adjSpectralRadius := by
  rw [adjSpectralRadius_def, Matrix.realSpectralRadius_def, Matrix.perronRoot_def]
  rfl

/-- First reduced Perron equation for `joinCliqueUnion s ns`:
`ρ * y = (s - 1) * y + ∑ i, ns i * x i`. -/
theorem perron_joinCliqueUnion_eq_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} (hs : 1 ≤ s) {ns : ι → ℕ} (hsum : 1 ≤ ∑ i : ι, ns i) :
    (joinCliqueUnion s ns).adjSpectralRadius * perronLeftVal s ns =
      ((s : ℝ) - 1) * perronLeftVal s ns + ∑ i : ι, (ns i : ℝ) * perronRightVal s ns i := by
  let G := joinCliqueUnion s ns
  have : Nontrivial (Fin s ⊕ Σ j : ι, Fin (ns j)) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_sum, Fintype.card_fin,
      card_cliqueUnion_verts]
    omega
  have hirr := (connected_joinCliqueUnion hs ns).isIrreducible_adjMatrix
  let u₀ : Fin s := ⟨0, by omega⟩
  have heig := congrFun (Matrix.mulVec_perronVec hirr) (.inl u₀)
  rw [perronRoot_adjMatrix_eq, Pi.smul_apply, smul_eq_mul,
    perronVec_joinCliqueUnion_inl hs ns u₀] at heig
  change G.adjSpectralRadius * perronLeftVal s ns = _
  rw [← heig]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply,
    joinCliqueUnion_adj_inl, joinCliqueUnion_adj_inl_inr, ↓reduceIte, one_mul]
  have hleft : ∑ u : Fin s, (if u₀ ≠ u then (1 : ℝ) else 0) *
      Matrix.perronVec (G.adjMatrix ℝ) (.inl u) = ((s : ℝ) - 1) * perronLeftVal s ns := by
    have h1 : ∀ u : Fin s, Matrix.perronVec (G.adjMatrix ℝ) (.inl u) = perronLeftVal s ns :=
      perronVec_joinCliqueUnion_inl hs ns
    simp only [h1, ← Finset.sum_mul]
    have hcnt : ∑ u : Fin s, (if u₀ ≠ u then (1 : ℝ) else 0) = (s : ℝ) - 1 := by
      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter fun u : Fin s ↦ u₀ ≠ u).card = s - 1 := by
        have h : (Finset.univ.filter fun u : Fin s ↦ u₀ ≠ u) = Finset.univ.erase u₀ := by
          ext u; simp [ne_comm]
        rw [h, Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ, Fintype.card_fin]
      rw [hcard, Nat.cast_sub hs, Nat.cast_one]
    rw [hcnt]
  have hright : ∑ p : Σ i : ι, Fin (ns i),
      Matrix.perronVec (G.adjMatrix ℝ) (.inr p) = ∑ i : ι, (ns i : ℝ) * perronRightVal s ns i := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : ∀ x : Fin (ns i),
        Matrix.perronVec (G.adjMatrix ℝ) (.inr ⟨i, x⟩) = perronRightVal s ns i :=
      perronVec_joinCliqueUnion_inr hs ns i
    simp [h1]
  rw [hleft, hright]

/-- Second reduced Perron equation for `joinCliqueUnion s ns`:
`ρ * x i = s * y + (ns i - 1) * x i` whenever `1 ≤ ns i`. -/
theorem perron_joinCliqueUnion_eq_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} (hs : 1 ≤ s) {ns : ι → ℕ} {i : ι} (hi : 1 ≤ ns i) :
    (joinCliqueUnion s ns).adjSpectralRadius * perronRightVal s ns i =
      (s : ℝ) * perronLeftVal s ns + ((ns i : ℝ) - 1) * perronRightVal s ns i := by
  let G := joinCliqueUnion s ns
  have hsum : 1 ≤ ∑ j : ι, ns j :=
    hi.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have : Nontrivial (Fin s ⊕ Σ j : ι, Fin (ns j)) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_sum, Fintype.card_fin,
      card_cliqueUnion_verts]
    omega
  have hirr := (connected_joinCliqueUnion hs ns).isIrreducible_adjMatrix
  let x₀ : Fin (ns i) := ⟨0, by omega⟩
  have heig := congrFun (Matrix.mulVec_perronVec hirr) (.inr ⟨i, x₀⟩)
  rw [perronRoot_adjMatrix_eq, Pi.smul_apply, smul_eq_mul,
    perronVec_joinCliqueUnion_inr hs ns i x₀] at heig
  change G.adjSpectralRadius * perronRightVal s ns i = _
  rw [← heig]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply,
    joinCliqueUnion_adj_inr_inl, ↓reduceIte, one_mul]
  have hleft : ∑ u : Fin s, Matrix.perronVec (G.adjMatrix ℝ) (.inl u) =
      (s : ℝ) * perronLeftVal s ns := by
    have h1 : ∀ u : Fin s, Matrix.perronVec (G.adjMatrix ℝ) (.inl u) = perronLeftVal s ns :=
      perronVec_joinCliqueUnion_inl hs ns
    simp [h1]
  have hright : ∑ p : Σ j : ι, Fin (ns j),
      (if G.Adj (.inr ⟨i, x₀⟩) (.inr p) then (1 : ℝ) else 0) *
        Matrix.perronVec (G.adjMatrix ℝ) (.inr p) =
      ((ns i : ℝ) - 1) * perronRightVal s ns i := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · have h1 : ∀ x : Fin (ns i),
          Matrix.perronVec (G.adjMatrix ℝ) (.inr ⟨i, x⟩) = perronRightVal s ns i :=
        perronVec_joinCliqueUnion_inr hs ns i
      simp_rw [h1]
      dsimp only [G]
      simp only [joinCliqueUnion_adj_inr, ne_eq, Sigma.mk.injEq, heq_eq_eq, true_and, and_true]
      rw [← Finset.sum_mul]
      have hcnt : ∑ x : Fin (ns i), (if ¬ x₀ = x then (1 : ℝ) else 0) = (ns i : ℝ) - 1 := by
        rw [Finset.sum_boole]
        have hcard : (Finset.univ.filter fun x : Fin (ns i) ↦ ¬ x₀ = x).card = ns i - 1 := by
          have h : (Finset.univ.filter fun x : Fin (ns i) ↦ ¬ x₀ = x) = Finset.univ.erase x₀ := by
            ext x; simp [eq_comm]
          rw [h, Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, Fintype.card_fin]
        rw [hcard, Nat.cast_sub hi, Nat.cast_one]
      rw [hcnt]
    · intro j _ hji
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hadj : ¬ G.Adj (.inr ⟨i, x₀⟩) (.inr ⟨j, y⟩) := fun h ↦ hji h.2.symm
      simp [hadj]
    · intro hi_mem
      exact absurd (Finset.mem_univ i) hi_mem
  rw [hleft, hright]

end PerronSymmetry

/-! ### Clique Spectral Radius Lower Bound and Eigenvector Order -/

section CliqueLowerBound

/-- If `s ≥ 1`, `1 ≤ ns i`, and the remaining cliques have at least `1` vertex in total, then
`K_{s + ns i}` embeds as a proper subgraph of `joinCliqueUnion s ns`, so
`(s + ns i - 1 : ℝ) < (joinCliqueUnion s ns).adjSpectralRadius`. -/
theorem lt_adjSpectralRadius_joinCliqueUnion_of_clique {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} (hs : 1 ≤ s) {ns : ι → ℕ} {i : ι} (hi : 1 ≤ ns i)
    (hother : ∃ j : ι, j ≠ i ∧ 1 ≤ ns j) :
    ((s + ns i : ℕ) : ℝ) - 1 < (joinCliqueUnion s ns).adjSpectralRadius := by
  let V := Fin s ⊕ Σ j : ι, Fin (ns j)
  let G := joinCliqueUnion s ns
  obtain ⟨j, hji, hj⟩ := hother
  have hsum : 1 ≤ ∑ r : ι, ns r :=
    hi.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have : Nontrivial V := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_sum, Fintype.card_fin,
      card_cliqueUnion_verts]
    omega
  have hirr := (connected_joinCliqueUnion hs ns).isIrreducible_adjMatrix
  let w : V → ℝ := Matrix.perronVec (G.adjMatrix ℝ)
  have hw_pos : ∀ z : V, 0 < w z := Matrix.perronVec_pos hirr
  have hw_eig : G.adjMatrix ℝ *ᵥ w = G.adjSpectralRadius • w := by
    rw [← perronRoot_adjMatrix_eq]
    exact Matrix.mulVec_perronVec hirr
  let v : V → ℝ := fun z ↦ match z with
    | .inl _ => 1
    | .inr ⟨r, _⟩ => if r = i then 1 else 0
  let r₀ : ℝ := ((s + ns i : ℕ) : ℝ) - 1
  have hAv_inl : ∀ u : Fin s, (G.adjMatrix ℝ *ᵥ v) (.inl u) = r₀ * v (.inl u) := by
    intro u
    dsimp only [G]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply,
      joinCliqueUnion_adj_inl, joinCliqueUnion_adj_inl_inr, ↓reduceIte, one_mul, mul_one, v, r₀,
      Nat.cast_add]
    have hleft : ∑ u' : Fin s, (if u ≠ u' then (1 : ℝ) else 0) = (s : ℝ) - 1 := by
      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter fun u' : Fin s ↦ u ≠ u').card = s - 1 := by
        have h : (Finset.univ.filter fun u' : Fin s ↦ u ≠ u') = Finset.univ.erase u := by
          ext u'; simp [ne_comm]
        rw [h, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      rw [hcard, Nat.cast_sub hs, Nat.cast_one]
    have hright : ∑ p : Σ r : ι, Fin (ns r), (if p.1 = i then (1 : ℝ) else 0) = (ns i : ℝ) := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single i]
      · simp
      · intro r _ hri; simp [hri]
      · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
    rw [hleft, hright]
    ring
  have hAv_inr_eq : ∀ x : Fin (ns i), (G.adjMatrix ℝ *ᵥ v) (.inr ⟨i, x⟩) =
      r₀ * v (.inr ⟨i, x⟩) := by
    intro x
    dsimp only [G]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply,
      joinCliqueUnion_adj_inr_inl, ↓reduceIte, one_mul, v, r₀, Nat.cast_add]
    have hleft : ∑ _ : Fin s, (1 : ℝ) = (s : ℝ) := by simp
    have hright : ∑ p : Σ r : ι, Fin (ns r),
        (if (joinCliqueUnion s ns).Adj (.inr ⟨i, x⟩) (.inr p) then (1 : ℝ) else 0) *
          (if p.1 = i then (1 : ℝ) else 0) = (ns i : ℝ) - 1 := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single i]
      · simp only [joinCliqueUnion_adj_inr, ne_eq, Sigma.mk.injEq, heq_eq_eq, true_and, and_true,
          ↓reduceIte, mul_one]
        rw [Finset.sum_boole]
        have hcard : (Finset.univ.filter fun x' : Fin (ns i) ↦ ¬ x = x').card = ns i - 1 := by
          have h : (Finset.univ.filter fun x' : Fin (ns i) ↦ ¬ x = x') = Finset.univ.erase x := by
            ext x'; simp [ne_comm]
          rw [h, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
        rw [hcard, Nat.cast_sub hi, Nat.cast_one]
      · intro r _ hri; simp [hri]
      · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
    rw [hleft, hright]
    ring
  have hAv_inr_ne : ∀ (r : ι) (hr : r ≠ i) (x : Fin (ns r)),
      (G.adjMatrix ℝ *ᵥ v) (.inr ⟨r, x⟩) = (s : ℝ) := by
    intro r hr x
    dsimp only [G]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply,
      joinCliqueUnion_adj_inr_inl, ↓reduceIte, one_mul, v]
    have hleft : ∑ _ : Fin s, (1 : ℝ) = (s : ℝ) := by simp
    have hright : ∑ p : Σ q : ι, Fin (ns q),
        (if (joinCliqueUnion s ns).Adj (.inr ⟨r, x⟩) (.inr p) then (1 : ℝ) else 0) *
          (if p.1 = i then (1 : ℝ) else 0) = 0 := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases hqi : q = i
      · subst hqi
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hadj : ¬ (joinCliqueUnion s ns).Adj (.inr ⟨r, x⟩) (.inr ⟨q, y⟩) := fun h ↦ hr h.2
        simp [hadj]
      · simp [hqi]
    rw [hleft, hright, add_zero]
  have hAv_ge : ∀ z : V, r₀ * v z ≤ (G.adjMatrix ℝ *ᵥ v) z := by
    rintro (u | ⟨r, x⟩)
    · rw [hAv_inl u]
    · by_cases hri : r = i
      · subst hri; rw [hAv_inr_eq x]
      · rw [hAv_inr_ne r hri x]
        simp only [v, hri, ↓reduceIte, mul_zero]
        positivity
  let z₀ : V := .inr ⟨j, ⟨0, by omega⟩⟩
  have hAv_gt : r₀ * v z₀ < (G.adjMatrix ℝ *ᵥ v) z₀ := by
    dsimp only [z₀]
    rw [hAv_inr_ne j hji _]
    simp only [v, hji, ↓reduceIte, mul_zero]
    exact_mod_cast (by omega : 0 < s)
  have hinner_lt : r₀ * (w ⬝ᵥ v) < w ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_lt_sum ?_ ⟨z₀, Finset.mem_univ z₀, ?_⟩
    · intro z _
      have := mul_le_mul_of_nonneg_left (hAv_ge z) (hw_pos z).le
      linarith
    · have := mul_lt_mul_of_pos_left hAv_gt (hw_pos z₀)
      linarith
  have hsymm_inner : w ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = G.adjSpectralRadius * (w ⬝ᵥ v) := by
    have h1 : (G.adjMatrix ℝ *ᵥ w) ⬝ᵥ v = w ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        (G.isSymm_adjMatrix (α := ℝ)).eq, dotProduct_comm]
    rw [← h1, hw_eig, smul_dotProduct, smul_eq_mul]
  have hwv_pos : 0 < w ⬝ᵥ v := by
    let u₀ : V := .inl ⟨0, by omega⟩
    have hterm_pos : 0 < w u₀ * v u₀ := by
      have hv1 : v u₀ = 1 := rfl
      rw [hv1, mul_one]
      exact hw_pos u₀
    have hle_sum : w u₀ * v u₀ ≤ ∑ z : V, w z * v z := by
      refine Finset.single_le_sum (f := fun z : V ↦ w z * v z) (fun z _ ↦ ?_) (Finset.mem_univ u₀)
      rcases z with a | ⟨r, x⟩
      · have hv1 : v (.inl a) = 1 := rfl
        rw [hv1, mul_one]
        exact (hw_pos _).le
      · dsimp only [v]; split_ifs
        · rw [mul_one]; exact (hw_pos _).le
        · rw [mul_zero]
    simp only [dotProduct]
    linarith
  nlinarith

/-- Lower bound `(n - δ + k - 4 : ℝ) < (extremalCriticalGraph n δ k).adjSpectralRadius`
from the clique $K_\delta \vee K_{n - 2\delta + k - 3}$ inside `extremalCriticalGraph n δ k`. -/
theorem sub_lt_adjSpectralRadius_extremalCriticalGraph {n δ k : ℕ}
    (hδ : k + 1 ≤ δ) (hn : 2 * δ + 4 ≤ n + k) :
    ((n + k - δ - 4 : ℕ) : ℝ) < (extremalCriticalGraph n δ k).adjSpectralRadius := by
  have h0 : 1 ≤ triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 0 := by
    rw [triangleProfile_zero]; omega
  have h1 : 1 ≤ triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 1 := by
    rw [triangleProfile_one]; omega
  have hne10 : (1 : Fin (δ - k + 2)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  have hlt := lt_adjSpectralRadius_joinCliqueUnion_of_clique (by omega : 1 ≤ δ) h0
    ⟨1, hne10, h1⟩
  rw [triangleProfile_zero] at hlt
  have hcard : δ + (n + k - 2 * δ - 3) = n + k - δ - 3 := by omega
  rw [hcard] at hlt
  have hcast : ((n + k - δ - 3 : ℕ) : ℝ) - 1 = ((n + k - δ - 4 : ℕ) : ℝ) := by
    have hsub : (n + k - δ - 3 : ℕ) = (n + k - δ - 4) + 1 := by omega
    rw [hsub, Nat.cast_add, Nat.cast_one]
    ring
  change ((n + k - δ - 3 : ℕ) : ℝ) - 1 < (extremalCriticalGraph n δ k).adjSpectralRadius at hlt
  linarith

/-- In `joinCliqueUnion s ns` (`s ≥ 1`), if `1 ≤ ns j ≤ ns i`, then
`perronRightVal s ns j ≤ perronRightVal s ns i`. -/
theorem perronRightVal_le_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} (hs : 1 ≤ s) {ns : ι → ℕ} {i j : ι} (hj : 1 ≤ ns j) (hji : ns j ≤ ns i) :
    perronRightVal s ns j ≤ perronRightVal s ns i := by
  have hi : 1 ≤ ns i := hj.trans hji
  let G := joinCliqueUnion s ns
  have hsum : 1 ≤ ∑ r : ι, ns r :=
    hi.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have hy_pos : 0 < perronLeftVal s ns := perronLeftVal_pos hs hsum
  have hxi_pos : 0 < perronRightVal s ns i := perronRightVal_pos hs hi
  have hxj_pos : 0 < perronRightVal s ns j := perronRightVal_pos hs hj
  have heq_i := perron_joinCliqueUnion_eq_right hs hi
  have heq_j := perron_joinCliqueUnion_eq_right hs hj
  have hrel : (G.adjSpectralRadius - ((ns i : ℝ) - 1)) * perronRightVal s ns i =
      (G.adjSpectralRadius - ((ns j : ℝ) - 1)) * perronRightVal s ns j := by
    linarith
  have hρ_gt_i : (ns i : ℝ) - 1 < G.adjSpectralRadius := by
    have hpos_i : 0 < (s : ℝ) * perronLeftVal s ns := mul_pos (by exact_mod_cast hs) hy_pos
    nlinarith [heq_i]
  have hdiff_le : G.adjSpectralRadius - ((ns i : ℝ) - 1) ≤
      G.adjSpectralRadius - ((ns j : ℝ) - 1) := by
    have hcast : (ns j : ℝ) ≤ (ns i : ℝ) := by exact_mod_cast hji
    linarith
  have hpos_fac : 0 < G.adjSpectralRadius - ((ns i : ℝ) - 1) := by linarith
  nlinarith

end CliqueLowerBound

/-! ### Lemma 2.4, Lemma 2.3, and Section 1 Spectral Comparisons -/

section Lemma24AndSection1

/-- **Lemma 2.4**: for an antitone sequence `ns : Fin (t + 2) → ℕ` with
`ns 1 ≥ 3`, `ns i ≥ p ≥ 1` for all `i`, `∑ i, ns i + s = n`, `s ≥ 1`, and
`ns 0 < n - s - t * p - 3`,
`ρ(K_s ∨ (K_{n_1} ∪ ... ∪ K_{n_{t+2}})) < ρ(K_s ∨ (K_{n - s - tp - 3} ∪ K_3 ∪ t K_p))`. -/
theorem adjSpectralRadius_joinCliqueUnion_lt_joinCliqueWithTriangle {t s n p : ℕ}
    (hs : 1 ≤ s) (hp1 : 1 ≤ p) {ns : Fin (t + 2) → ℕ}
    (hsum : ∑ i : Fin (t + 2), ns i + s = n) (hanti : Antitone ns) (h1 : 3 ≤ ns 1)
    (hp : ∀ i : Fin (t + 2), p ≤ ns i) (hlt : ns 0 < n - s - t * p - 3) :
    (joinCliqueUnion s ns).adjSpectralRadius <
      (joinCliqueWithTriangle s (n - s - t * p - 3) t p).adjSpectralRadius := by
  have h01 : ns 1 ≤ ns 0 := hanti (Fin.zero_le 1)
  let V := Fin s ⊕ Σ i : Fin (t + 2), Fin (ns i)
  let G := joinCliqueUnion s ns
  let part : V → Option (Fin (t + 2)) := fun v ↦
    match v with
    | .inl _ => none
    | .inr ⟨⟨0, _⟩, _⟩ => some 0
    | .inr ⟨⟨1, _⟩, x⟩ => if x.val < 3 then some 1 else some 0
    | .inr ⟨⟨j + 2, hj⟩, x⟩ => if x.val < p then some ⟨j + 2, hj⟩ else some 0
  let G' : SimpleGraph V :=
    { Adj := fun a b ↦ a ≠ b ∧ (part a = none ∨ part b = none ∨ part a = part b)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let _ : DecidableRel G'.Adj := fun a b ↦
    inferInstanceAs (Decidable (a ≠ b ∧ (part a = none ∨ part b = none ∨ part a = part b)))
  have hsum_ns : ∑ i : Fin (t + 2), ns i = n - s := by omega
  have h0_pos : 1 ≤ ns 0 := by omega
  have hcard_none : Fintype.card {v : V // part v = none} = s := by
    rw [Fintype.card_subtype]
    have hfil : (Finset.univ.filter fun v : V ↦ part v = none) =
        Finset.univ.image (Sum.inl : Fin s → V) := by
      ext (u | ⟨⟨_ | _ | j, hj⟩, x⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, part, Finset.mem_image]
        exact ⟨fun _ ↦ ⟨u, rfl⟩, fun _ ↦ trivial⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, part, Finset.mem_image,
          reduceCtorEq, and_false, exists_false]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, part, Finset.mem_image,
          reduceCtorEq, and_false, exists_false, iff_false]
        split_ifs <;> simp
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, part, Finset.mem_image,
          reduceCtorEq, and_false, exists_false, iff_false]
        split_ifs <;> simp
    rw [hfil, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
      Fintype.card_fin]
  have hcard_one : Fintype.card {v : V // part v = some ⟨1, by omega⟩} = 3 := by
    rw [Fintype.card_subtype]
    have hns1 : 3 ≤ ns ⟨1, by omega⟩ := h1
    let emb : Fin 3 ↪ V :=
      ⟨fun z ↦ .inr ⟨⟨1, by omega⟩, ⟨z.val, by omega⟩⟩, fun z₁ z₂ h ↦ by
        have heq := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
        exact Fin.ext (Fin.mk.inj heq)⟩
    have hfil : (Finset.univ.filter fun v : V ↦ part v = some ⟨1, by omega⟩) =
        Finset.univ.image emb := by
      ext (u | ⟨⟨_ | _ | r, hr⟩, x⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, part, Finset.mem_image, emb,
          reduceCtorEq, and_false, exists_false]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, part, Finset.mem_image, emb,
          Option.some.injEq]
        refine ⟨fun h ↦ absurd (congrArg Fin.val h) (by simp), ?_⟩
        rintro ⟨_, h⟩
        have hrval := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj h)).1
        simp at hrval
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, part, Finset.mem_image, emb]
        split_ifs with hx3
        · refine ⟨fun _ ↦ ⟨⟨x.val, hx3⟩, ?_⟩, fun _ ↦ rfl⟩
          exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)))
        · simp only [Option.some.injEq]
          refine ⟨fun h ↦ absurd (congrArg Fin.val h) (by simp), ?_⟩
          rintro ⟨z, hz⟩
          have hxval := Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hz)).2)
          omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, part, Finset.mem_image, emb]
        split_ifs with hxp
        · simp only [Option.some.injEq]
          refine ⟨fun h ↦ absurd (congrArg Fin.val h) (by simp), ?_⟩
          rintro ⟨z, hz⟩
          have hrval := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj hz)).1
          simp at hrval
        · simp only [Option.some.injEq]
          refine ⟨fun h ↦ absurd (congrArg Fin.val h) (by simp), ?_⟩
          rintro ⟨z, hz⟩
          have hrval := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj hz)).1
          simp at hrval
    rw [hfil, Finset.card_image_of_injective _ emb.injective, Finset.card_univ,
      Fintype.card_fin]
  have hcard_tail : ∀ m : Fin t,
      Fintype.card {v : V // part v = some ⟨m.val + 2, by omega⟩} = p := by
    intro m
    rw [Fintype.card_subtype]
    have hpm : p ≤ ns ⟨m.val + 2, by omega⟩ := hp _
    let emb : Fin p ↪ V :=
      ⟨fun z ↦ .inr ⟨⟨m.val + 2, by omega⟩, ⟨z.val, by omega⟩⟩, fun z₁ z₂ h ↦ by
        have heq := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
        exact Fin.ext (Fin.mk.inj heq)⟩
    have hfil : (Finset.univ.filter fun v : V ↦ part v = some ⟨m.val + 2, by omega⟩) =
        Finset.univ.image emb := by
      ext (u | ⟨⟨_ | _ | r, hr⟩, x⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, part, Finset.mem_image, emb,
          reduceCtorEq, and_false, exists_false]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, part, Finset.mem_image, emb,
          Option.some.injEq]
        refine ⟨fun h ↦ absurd (congrArg Fin.val h) (by simp), ?_⟩
        rintro ⟨_, h⟩
        have hrval := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj h)).1
        simp at hrval
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, part, Finset.mem_image, emb]
        split_ifs with hx3
        · simp only [Option.some.injEq]
          refine ⟨fun h ↦ absurd (congrArg Fin.val h) (by simp), ?_⟩
          rintro ⟨z, hz⟩
          have hrval := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj hz)).1
          simp at hrval
        · simp only [Option.some.injEq]
          refine ⟨fun h ↦ absurd (congrArg Fin.val h) (by simp), ?_⟩
          rintro ⟨z, hz⟩
          have hrval := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj hz)).1
          simp at hrval
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, part, Finset.mem_image, emb]
        split_ifs with hxp
        · simp only [Option.some.injEq, Fin.mk.injEq]
          constructor
          · intro hrm
            obtain rfl := Nat.add_right_cancel hrm
            refine ⟨⟨x.val, hxp⟩, ?_⟩
            exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)))
          · rintro ⟨z, hz⟩
            exact (congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj hz)).1).symm
        · simp only [Option.some.injEq]
          refine ⟨fun h ↦ absurd (congrArg Fin.val h) (by simp), ?_⟩
          rintro ⟨z, hz⟩
          have hrm := congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj hz)).1
          simp only at hrm
          obtain rfl := Nat.add_right_cancel hrm
          have hxval := Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hz)).2)
          exact absurd (hxval ▸ z.isLt) hxp
    rw [hfil, Finset.card_image_of_injective _ emb.injective, Finset.card_univ,
      Fintype.card_fin]
  have hiso : G' ≃g joinCliqueWithTriangle s (n - s - t * p - 3) t p := by
    refine isoJoinCliqueUnionOfPart G' s (triangleProfile (n - s - t * p - 3) t p) part
      (fun _ _ ↦ Iff.rfl) hcard_none ?_
    intro i
    rcases i with ⟨_ | _ | j, hj⟩
    · rw [show (⟨0, hj⟩ : Fin (t + 2)) = 0 from rfl, triangleProfile_zero]
      have hpart_sum : Fintype.card {v : V // part v = none} +
          ∑ r : Fin (t + 2), Fintype.card {v : V // part v = some r} = Fintype.card V := by
        simp_rw [Fintype.card_subtype]
        have hbi : (Finset.univ.filter fun v : V ↦ part v = none) ∪
            Finset.univ.biUnion (fun r : Fin (t + 2) ↦
              Finset.univ.filter fun v : V ↦ part v = some r) = Finset.univ := by
          ext v
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_biUnion, iff_true]
          cases part v with
          | none => exact Or.inl rfl
          | some r => exact Or.inr ⟨r, rfl⟩
        have hdisj1 : Disjoint (Finset.univ.filter fun v : V ↦ part v = none)
            (Finset.univ.biUnion fun r : Fin (t + 2) ↦
              Finset.univ.filter fun v : V ↦ part v = some r) := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          simp only [Finset.mem_filter, Finset.mem_biUnion] at hv1 hv2
          rcases hv2 with ⟨r, _, _, hr⟩
          rw [hv1.2] at hr
          cases hr
        have hdisj2 : Pairwise fun r₁ r₂ : Fin (t + 2) ↦
            Disjoint (Finset.univ.filter fun v : V ↦ part v = some r₁)
              (Finset.univ.filter fun v : V ↦ part v = some r₂) := by
          intro r₁ r₂ hne
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          simp only [Finset.mem_filter] at hv1 hv2
          rw [hv1.2] at hv2
          exact hne (Option.some.inj hv2.2)
        rw [← Finset.card_biUnion fun r₁ _ r₂ _ hne ↦ hdisj2 hne,
          ← Finset.card_union_of_disjoint hdisj1, hbi, Finset.card_univ]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (t + 2)))] at hpart_sum
      have hV_c : Fintype.card V = n := by
        rw [Fintype.card_sum, Fintype.card_fin, card_cliqueUnion_verts, hsum_ns]
        omega
      have herase_sum : ∑ r ∈ Finset.univ.erase (0 : Fin (t + 2)),
          Fintype.card {v : V // part v = some r} = 3 + t * p := by
        have heq_f : ∀ r ∈ Finset.univ.erase (0 : Fin (t + 2)),
            Fintype.card {v : V // part v = some r} =
              if r = ⟨1, by omega⟩ then 3 else p := by
          intro r hr
          rcases r with ⟨_ | _ | m, hm⟩
          · exact absurd rfl (Finset.ne_of_mem_erase hr)
          · simp only [↓reduceIte, hcard_one]
          · have hne1 : (⟨m + 2, hm⟩ : Fin (t + 2)) ≠ ⟨1, by omega⟩ := by
              intro h
              have hv := congrArg Fin.val h
              simp at hv
            simp only [hne1, ↓reduceIte, hcard_tail ⟨m, by omega⟩]
        rw [Finset.sum_congr rfl heq_f]
        have hne10 : (⟨1, by omega⟩ : Fin (t + 2)) ≠ 0 := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
        have hmem1 : (⟨1, by omega⟩ : Fin (t + 2)) ∈ Finset.univ.erase (0 : Fin (t + 2)) :=
          Finset.mem_erase.mpr ⟨hne10, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hmem1]
        have htail_p : ∑ r ∈ (Finset.univ.erase (0 : Fin (t + 2))).erase ⟨1, by omega⟩,
            (if r = ⟨1, by omega⟩ then 3 else p) = t * p := by
          have hcongr : ∑ r ∈ (Finset.univ.erase (0 : Fin (t + 2))).erase ⟨1, by omega⟩,
              (if r = ⟨1, by omega⟩ then 3 else p) =
              ∑ _ ∈ (Finset.univ.erase (0 : Fin (t + 2))).erase ⟨1, by omega⟩, p :=
            Finset.sum_congr rfl fun r hr ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hr)
          rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hmem1,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
          congr 1
        simp only [↓reduceIte, htail_p]
      omega
    · rw [show (⟨1, hj⟩ : Fin (t + 2)) = 1 from rfl, triangleProfile_one]
      exact hcard_one
    · rw [show (⟨j + 2, hj⟩ : Fin (t + 2)) = (⟨j, by omega⟩ : Fin t).succ.succ from rfl,
        triangleProfile_succ_succ]
      exact hcard_tail ⟨j, by omega⟩
  rw [← hiso.adjSpectralRadius_eq]
  have hsum_pos : 1 ≤ ∑ i : Fin (t + 2), ns i := by omega
  have : Nontrivial V := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_sum, Fintype.card_fin,
      card_cliqueUnion_verts]
    omega
  have hirr := (connected_joinCliqueUnion hs ns).isIrreducible_adjMatrix
  let w : V → ℝ := Matrix.perronVec (G.adjMatrix ℝ)
  have hw_pos : ∀ v : V, 0 < w v := Matrix.perronVec_pos hirr
  have hw_norm : w ⬝ᵥ w = 1 := Matrix.perronVec_dotProduct_self hirr
  have hw_eig : G.adjMatrix ℝ *ᵥ w = G.adjSpectralRadius • w := by
    rw [← perronRoot_adjMatrix_eq]
    exact Matrix.mulVec_perronVec hirr
  have hG_ray : w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) = G.adjSpectralRadius := by
    rw [hw_eig, dotProduct_smul, smul_eq_mul, hw_norm, mul_one]
  have hG'_ray : w ⬝ᵥ (G'.adjMatrix ℝ *ᵥ w) ≤ G'.adjSpectralRadius := by
    simpa [hw_norm] using G'.adjSpectralRadius_dotProduct_mulVec_le w
  let x : Fin (t + 2) → ℝ := fun i ↦ perronRightVal s ns i
  have hx_pos : ∀ i : Fin (t + 2), 0 < x i := fun i ↦
    perronRightVal_pos hs (hp1.trans (hp i))
  have hx0_ge : ∀ i : Fin (t + 2), x i ≤ x 0 := fun i ↦
    perronRightVal_le_of_le hs (hp1.trans (hp i)) (hanti (Fin.zero_le i))
  let excess : V → Bool := fun v ↦
    match v with
    | .inl _ => false
    | .inr ⟨⟨0, _⟩, _⟩ => false
    | .inr ⟨⟨1, _⟩, y⟩ => decide (3 ≤ y.val)
    | .inr ⟨⟨j + 2, _⟩, y⟩ => decide (p ≤ y.val)
  let diff : V → V → ℝ := fun u v ↦ w u * (G'.adjMatrix ℝ u v - G.adjMatrix ℝ u v) * w v
  have hdiff_symm : ∀ u v : V, diff u v = diff v u := fun u v ↦ by
    simp only [diff, adjMatrix_apply, G'.symm.iff, G.symm.iff]
    ring
  have hpart_false : ∀ z : V, excess z = false →
      part z = match z with | .inl _ => none | .inr ⟨i, _⟩ => some i := by
    rintro (u | ⟨⟨_ | _ | i, hi⟩, a⟩) hz
    · rfl
    · rfl
    · simp only [excess, decide_eq_false_iff_not, not_le] at hz
      dsimp only [part]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hz h
    · simp only [excess, decide_eq_false_iff_not, not_le] at hz
      dsimp only [part]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hz h
  have hpart_true : ∀ z : V, excess z = true → part z = some 0 := by
    rintro (u | ⟨⟨_ | _ | i, hi⟩, a⟩) hz <;> simp only [excess, decide_eq_true_eq] at hz
    · cases hz
    · cases hz
    · dsimp only [part]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hz)
    · dsimp only [part]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hz)
  have hdiff_ff : ∀ u v : V, excess u = false → excess v = false → diff u v = 0 := by
    intro u v hu hv
    simp only [diff, adjMatrix_apply]
    by_cases huv : u = v
    · subst huv; simp
    · have hiff : G'.Adj u v ↔ G.Adj u v := by
        rcases u with a | ⟨i, a⟩ <;> rcases v with b | ⟨j, b⟩
        · simp only [G, G', hpart_false (.inl a) hu, hpart_false (.inl b) hv,
            joinCliqueUnion_adj_inl, ne_eq, or_true, and_true]
          exact ⟨fun h h' ↦ h (congrArg Sum.inl h'), fun h h' ↦ h (Sum.inl.inj h')⟩
        · simp [G, G', hpart_false (.inl a) hu, hpart_false (.inr ⟨j, b⟩) hv]
        · simp [G, G', hpart_false (.inr ⟨i, a⟩) hu, hpart_false (.inl b) hv]
        · simp only [G, G', hpart_false (.inr ⟨i, a⟩) hu, hpart_false (.inr ⟨j, b⟩) hv,
            joinCliqueUnion_adj_inr, ne_eq, Option.some.injEq, reduceCtorEq, false_or]
          exact ⟨fun ⟨hne, hij⟩ ↦ ⟨fun h ↦ hne (congrArg Sum.inr h), hij⟩,
            fun ⟨hne, hij⟩ ↦ ⟨fun h ↦ hne (Sum.inr.inj h), hij⟩⟩
      by_cases hG : G.Adj u v
      · have hG' : G'.Adj u v := hiff.mpr hG
        simp [hG, hG']
      · have hG' : ¬ G'.Adj u v := fun h ↦ hG (hiff.mp h)
        simp [hG, hG']
  have hdiff_tt : ∀ u v : V, excess u = true → excess v = true → 0 ≤ diff u v := by
    intro u v hu hv
    simp only [diff, adjMatrix_apply]
    by_cases huv : u = v
    · subst huv; simp
    · have hG' : G'.Adj u v :=
        ⟨huv, Or.inr (Or.inr ((hpart_true u hu).trans (hpart_true v hv).symm))⟩
      simp only [hG', ↓reduceIte]
      split_ifs <;> nlinarith [(hw_pos u).le, (hw_pos v).le]
  have hex_inl : ∀ b : Fin s, excess (.inl b) = false := fun _ ↦ rfl
  have hex_zero : ∀ b : Fin (ns 0), excess (.inr ⟨0, b⟩) = false := fun _ ↦ rfl
  have hex_one : ∀ b : Fin (ns 1), excess (.inr ⟨1, b⟩) = decide (3 ≤ b.val) := fun _ ↦ rfl
  have hex_tail : ∀ (j : Fin t) (b : Fin (ns j.succ.succ)),
      excess (.inr ⟨j.succ.succ, b⟩) = decide (p ≤ b.val) := fun _ _ ↦ rfl
  have hpart_inl : ∀ b : Fin s, part (.inl b) = none := fun _ ↦ rfl
  have hpart_zero : ∀ b : Fin (ns 0), part (.inr ⟨0, b⟩) = some 0 := fun _ ↦ rfl
  have hpart_one : ∀ b : Fin (ns 1),
      part (.inr ⟨1, b⟩) = if b.val < 3 then some 1 else some 0 := fun _ ↦ rfl
  have hpart_tail : ∀ (j : Fin t) (b : Fin (ns j.succ.succ)),
      part (.inr ⟨j.succ.succ, b⟩) = if b.val < p then some j.succ.succ else some 0 :=
    fun _ _ ↦ rfl
  let F := Finset.univ.filter (fun v : V ↦ excess v = false)
  let T := Finset.univ.filter (fun v : V ↦ excess v = true)
  have hrow_pos : ∀ u ∈ T, 0 < ∑ v ∈ F, diff u v := by
    intro u huT
    have hu : excess u = true := (Finset.mem_filter.mp huT).2
    rcases u with a | ⟨⟨_ | _ | i, hi⟩, a⟩
    · exact Bool.noConfusion hu
    · exact Bool.noConfusion hu
    · simp only [excess, decide_eq_true_eq] at hu
      have hns1_gt : 3 < ns 1 := lt_of_le_of_lt hu a.isLt
      have hns0_gt : 3 < ns 0 := lt_of_lt_of_le hns1_gt h01
      have hwu : w (.inr ⟨⟨1, hi⟩, a⟩) = x 1 := perronVec_joinCliqueUnion_inr hs ns ⟨1, hi⟩ a
      have hpart_u : part (.inr ⟨⟨1, hi⟩, a⟩) = some 0 := by
        change (if a.val < 3 then some 1 else some 0) = some 0
        exact ite_eq_right_iff.mpr fun h ↦ by omega
      have hsum_row : ∑ v ∈ F, diff (.inr ⟨⟨1, hi⟩, a⟩) v =
          x 1 * ((ns 0 : ℝ) * x 0 - 3 * x 1) := by
        simp only [F, Finset.sum_filter]
        rw [Fintype.sum_sum_type, Fintype.sum_sigma]
        have hleft0 : ∑ b : Fin s,
            (if excess (.inl b) = false then diff (.inr ⟨⟨1, hi⟩, a⟩) (.inl b) else 0) = 0 := by
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have hadj' : G'.Adj (.inr ⟨⟨1, hi⟩, a⟩) (.inl b) :=
            ⟨(by intro h; cases h), Or.inr (Or.inl (hpart_inl b))⟩
          have hadj : G.Adj (.inr ⟨⟨1, hi⟩, a⟩) (.inl b) :=
            joinCliqueUnion_adj_inr_inl _ _
          simp only [hex_inl, ↓reduceIte, diff, adjMatrix_apply, hadj', hadj]
          ring
        rw [hleft0, zero_add, Fin.sum_univ_succ, Fin.sum_univ_succ]
        have hr0 : ∑ b : Fin (ns 0),
            (if excess (.inr ⟨0, b⟩) = false then diff (.inr ⟨⟨1, hi⟩, a⟩) (.inr ⟨0, b⟩) else 0) =
              (ns 0 : ℝ) * (x 1 * x 0) := by
          have hterm : ∀ b : Fin (ns 0),
              (if excess (.inr ⟨0, b⟩) = false then
                diff (.inr ⟨⟨1, hi⟩, a⟩) (.inr ⟨0, b⟩) else 0) = x 1 * x 0 := by
            intro b
            have hwb : w (.inr ⟨0, b⟩) = x 0 := perronVec_joinCliqueUnion_inr hs ns 0 b
            have hadj' : G'.Adj (.inr ⟨⟨1, hi⟩, a⟩) (.inr ⟨0, b⟩) :=
              ⟨(by intro h; cases h), Or.inr (Or.inr (hpart_u.trans (hpart_zero b).symm))⟩
            have hadj : ¬ G.Adj (.inr ⟨⟨1, hi⟩, a⟩) (.inr ⟨0, b⟩) := by simp [G]
            simp only [hex_zero, ↓reduceIte, diff, adjMatrix_apply, hadj', hadj, hwu, hwb]
            ring
          simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hr1 : ∑ b : Fin (ns (Fin.succ 0)),
            (if excess (.inr ⟨Fin.succ 0, b⟩) = false then
              diff (.inr ⟨⟨1, hi⟩, a⟩) (.inr ⟨Fin.succ 0, b⟩) else 0) =
              (3 : ℝ) * -(x 1 * x 1) := by
          have hex_succ0 : ∀ b : Fin (ns (Fin.succ 0)),
              excess (.inr ⟨Fin.succ 0, b⟩) = decide (3 ≤ b.val) := fun _ ↦ rfl
          have hpart_succ0 : ∀ b : Fin (ns (Fin.succ 0)),
              part (.inr ⟨Fin.succ 0, b⟩) = if b.val < 3 then some 1 else some 0 := fun _ ↦ rfl
          have hterm : ∀ b : Fin (ns (Fin.succ 0)),
              (if excess (.inr ⟨Fin.succ 0, b⟩) = false then
                diff (.inr ⟨⟨1, hi⟩, a⟩) (.inr ⟨Fin.succ 0, b⟩) else 0) =
                if b.val < 3 then -(x 1 * x 1) else 0 := by
            intro b
            rw [hex_succ0]
            by_cases hb3 : b.val < 3
            · have hwb : w (.inr ⟨Fin.succ 0, b⟩) = x 1 :=
                perronVec_joinCliqueUnion_inr hs ns (Fin.succ 0) b
              have hne : (⟨1, hi⟩ : Fin (t + 2)) = Fin.succ 0 := rfl
              have hne_v : (⟨⟨1, hi⟩, a⟩ : Σ r : Fin (t + 2), Fin (ns r)) ≠
                  ⟨Fin.succ 0, b⟩ := by
                intro h
                have hval := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
                omega
              have hadj' : ¬ G'.Adj (.inr ⟨⟨1, hi⟩, a⟩) (.inr ⟨Fin.succ 0, b⟩) := by
                intro h
                rcases h.2 with h1 | h2 | h3
                · rw [hpart_u] at h1; cases h1
                · rw [hpart_succ0] at h2; split_ifs at h2
                · rw [hpart_u, hpart_succ0] at h3; split_ifs at h3; cases h3
              have hadj : G.Adj (.inr ⟨⟨1, hi⟩, a⟩) (.inr ⟨Fin.succ 0, b⟩) :=
                joinCliqueUnion_adj_inr.mpr ⟨hne_v, hne⟩
              have hdec : decide (3 ≤ b.val) = false := decide_eq_false (by omega)
              simp only [hdec, ↓reduceIte, hb3, diff, adjMatrix_apply, hadj', hadj, hwu, hwb]
              ring
            · have hdec : decide (3 ≤ b.val) = true := decide_eq_true (by omega)
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb3, hdec]
              rfl
          simp_rw [hterm]
          have hns1 : ns (Fin.succ 0) = ns 1 := rfl
          have hcard3 :
              (Finset.univ.filter fun b : Fin (ns (Fin.succ 0)) ↦ b.val < 3).card = 3 := by
            let emb3 : Fin 3 ↪ Fin (ns (Fin.succ 0)) :=
              ⟨fun z ↦ ⟨z.val, by omega⟩, fun z₁ z₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
            have hfil3 : (Finset.univ.filter fun b : Fin (ns (Fin.succ 0)) ↦ b.val < 3) =
                Finset.univ.image emb3 := by
              ext b
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb3]
              exact ⟨fun hb ↦ ⟨⟨b.val, hb⟩, Fin.ext rfl⟩, fun ⟨z, hz⟩ ↦ hz ▸ z.isLt⟩
            rw [hfil3, Finset.card_image_of_injective _ emb3.injective, Finset.card_univ,
              Fintype.card_fin]
          rw [← Finset.sum_filter, Finset.sum_const, hcard3, nsmul_eq_mul]
          norm_num
        have hrtail : ∑ j : Fin t, ∑ b : Fin (ns j.succ.succ),
            (if excess (.inr ⟨j.succ.succ, b⟩) = false then
              diff (.inr ⟨⟨1, hi⟩, a⟩) (.inr ⟨j.succ.succ, b⟩) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
          rw [hex_tail]
          by_cases hbp : b.val < p
          · have hadj' : ¬ G'.Adj (.inr ⟨⟨1, hi⟩, a⟩) (.inr ⟨j.succ.succ, b⟩) := by
              intro h
              rcases h.2 with h1 | h2 | h3
              · rw [hpart_u] at h1; cases h1
              · rw [hpart_tail] at h2; split_ifs at h2
              · rw [hpart_u, hpart_tail] at h3
                split_ifs at h3
                exact Fin.succ_ne_zero _ (Option.some.inj h3).symm
            have hadj : ¬ G.Adj (.inr ⟨⟨1, hi⟩, a⟩) (.inr ⟨j.succ.succ, b⟩) := by
              intro h
              have hval := congrArg Fin.val h.2
              simp at hval
            have hdec : decide (p ≤ b.val) = false := decide_eq_false (by omega)
            simp only [hdec, ↓reduceIte, diff, adjMatrix_apply, hadj', hadj]
            ring
          · have hdec : decide (p ≤ b.val) = true := decide_eq_true (by omega)
            simp only [hdec, Bool.true_eq_false, ↓reduceIte]
        rw [hr0, hr1, hrtail]
        ring
      rw [hsum_row]
      have hx1_pos : 0 < x 1 := hx_pos 1
      have hx10 : x 1 ≤ x 0 := hx0_ge 1
      have h3_lt : (3 : ℝ) < (ns 0 : ℝ) := by exact_mod_cast hns0_gt
      have hmul3 : (3 : ℝ) * x 1 < (ns 0 : ℝ) * x 0 :=
        mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h3_lt hx10 (by positivity) (hx_pos 0)
      nlinarith
    · simp only [excess, decide_eq_true_eq] at hu
      let idx : Fin (t + 2) := ⟨i + 2, hi⟩
      have hnsi_gt : p < ns idx := lt_of_le_of_lt hu a.isLt
      have hns0_gt : p < ns 0 := lt_of_lt_of_le hnsi_gt (hanti (Fin.zero_le idx))
      have hwu : w (.inr ⟨idx, a⟩) = x idx := perronVec_joinCliqueUnion_inr hs ns idx a
      have hpart_u : part (.inr ⟨idx, a⟩) = some 0 := by
        change (if a.val < p then some idx else some 0) = some 0
        exact ite_eq_right_iff.mpr fun h ↦ by omega
      have hsum_row : ∑ v ∈ F, diff (.inr ⟨idx, a⟩) v =
          x idx * ((ns 0 : ℝ) * x 0 - (p : ℝ) * x idx) := by
        simp only [F, Finset.sum_filter]
        rw [Fintype.sum_sum_type, Fintype.sum_sigma]
        have hleft0 : ∑ b : Fin s,
            (if excess (.inl b) = false then diff (.inr ⟨idx, a⟩) (.inl b) else 0) = 0 := by
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have hadj' : G'.Adj (.inr ⟨idx, a⟩) (.inl b) :=
            ⟨(by intro h; cases h), Or.inr (Or.inl (hpart_inl b))⟩
          have hadj : G.Adj (.inr ⟨idx, a⟩) (.inl b) :=
            joinCliqueUnion_adj_inr_inl _ _
          simp only [hex_inl, ↓reduceIte, diff, adjMatrix_apply, hadj', hadj]
          ring
        rw [hleft0, zero_add, Fin.sum_univ_succ, Fin.sum_univ_succ]
        have hr0 : ∑ b : Fin (ns 0),
            (if excess (.inr ⟨0, b⟩) = false then diff (.inr ⟨idx, a⟩) (.inr ⟨0, b⟩) else 0) =
              (ns 0 : ℝ) * (x idx * x 0) := by
          have hterm : ∀ b : Fin (ns 0),
              (if excess (.inr ⟨0, b⟩) = false then
                diff (.inr ⟨idx, a⟩) (.inr ⟨0, b⟩) else 0) = x idx * x 0 := by
            intro b
            have hwb : w (.inr ⟨0, b⟩) = x 0 := perronVec_joinCliqueUnion_inr hs ns 0 b
            have hadj' : G'.Adj (.inr ⟨idx, a⟩) (.inr ⟨0, b⟩) :=
              ⟨(by intro h
                   have h0 := congrArg Fin.val (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
                   dsimp [idx] at h0
                   omega),
               Or.inr (Or.inr (hpart_u.trans (hpart_zero b).symm))⟩
            have hadj : ¬ G.Adj (.inr ⟨idx, a⟩) (.inr ⟨0, b⟩) := by simp [G, idx]
            simp only [hex_zero, ↓reduceIte, diff, adjMatrix_apply, hadj', hadj, hwu, hwb]
            ring
          simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hr1 : ∑ b : Fin (ns (Fin.succ 0)),
            (if excess (.inr ⟨Fin.succ 0, b⟩) = false then
              diff (.inr ⟨idx, a⟩) (.inr ⟨Fin.succ 0, b⟩) else 0) = 0 := by
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have hex_b : excess (.inr ⟨Fin.succ 0, b⟩) = decide (3 ≤ b.val) := rfl
          rw [hex_b]
          by_cases hb3 : b.val < 3
          · have hadj' : ¬ G'.Adj (.inr ⟨idx, a⟩) (.inr ⟨Fin.succ 0, b⟩) := by
              intro h
              rcases h.2 with h1 | h2 | h3
              · rw [hpart_u] at h1; cases h1
              · change (if b.val < 3 then some 1 else some 0) = none at h2
                split_ifs at h2
              · rw [hpart_u] at h3
                change some 0 = (if b.val < 3 then some 1 else some 0) at h3
                split_ifs at h3; cases h3
            have hadj : ¬ G.Adj (.inr ⟨idx, a⟩) (.inr ⟨Fin.succ 0, b⟩) := by
              intro h
              have hval := congrArg Fin.val h.2
              simp [idx] at hval
            have hdec : decide (3 ≤ b.val) = false := decide_eq_false (by omega)
            simp only [hdec, ↓reduceIte, diff, adjMatrix_apply, hadj', hadj]
            ring
          · have hdec : decide (3 ≤ b.val) = true := decide_eq_true (by omega)
            simp only [hdec, Bool.true_eq_false, ↓reduceIte]
        have hrtail : ∑ j : Fin t, ∑ b : Fin (ns j.succ.succ),
            (if excess (.inr ⟨j.succ.succ, b⟩) = false then
              diff (.inr ⟨idx, a⟩) (.inr ⟨j.succ.succ, b⟩) else 0) =
              (p : ℝ) * -(x idx * x idx) := by
          let j₀ : Fin t := ⟨i, by omega⟩
          rw [Finset.sum_eq_single j₀]
          · have hj₀_eq : j₀.succ.succ = idx := rfl
            rw [hj₀_eq]
            have hterm : ∀ b : Fin (ns idx),
                (if excess (.inr ⟨idx, b⟩) = false then
                  diff (.inr ⟨idx, a⟩) (.inr ⟨idx, b⟩) else 0) =
                  if b.val < p then -(x idx * x idx) else 0 := by
              intro b
              have hex_b : excess (.inr ⟨idx, b⟩) = decide (p ≤ b.val) := rfl
              rw [hex_b]
              by_cases hbp : b.val < p
              · have hwb : w (.inr ⟨idx, b⟩) = x idx := perronVec_joinCliqueUnion_inr hs ns idx b
                have hne_v : (⟨idx, a⟩ : Σ r : Fin (t + 2), Fin (ns r)) ≠ ⟨idx, b⟩ := by
                  intro h
                  have hval := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
                  omega
                have hadj' : ¬ G'.Adj (.inr ⟨idx, a⟩) (.inr ⟨idx, b⟩) := by
                  intro h
                  rcases h.2 with h1 | h2 | h3
                  · rw [hpart_u] at h1; cases h1
                  · change (if b.val < p then some idx else some 0) = none at h2
                    split_ifs at h2
                  · rw [hpart_u] at h3
                    change some 0 = (if b.val < p then some idx else some 0) at h3
                    split_ifs at h3
                    have h0 := congrArg Fin.val (Option.some.inj h3)
                    dsimp [idx] at h0
                    omega
                have hadj : G.Adj (.inr ⟨idx, a⟩) (.inr ⟨idx, b⟩) :=
                  joinCliqueUnion_adj_inr.mpr ⟨hne_v, rfl⟩
                have hdec : decide (p ≤ b.val) = false := decide_eq_false (by omega)
                simp only [hdec, ↓reduceIte, hbp, diff, adjMatrix_apply, hadj', hadj, hwu, hwb]
                ring
              · have hdec : decide (p ≤ b.val) = true := decide_eq_true (by omega)
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbp, hdec]
                rfl
            simp_rw [hterm, ← Finset.sum_filter]
            have hcardp : (Finset.univ.filter fun b : Fin (ns idx) ↦ b.val < p).card = p := by
              let embp : Fin p ↪ Fin (ns idx) :=
                ⟨fun z ↦ ⟨z.val, by omega⟩, fun z₁ z₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
              have hfilp : (Finset.univ.filter fun b : Fin (ns idx) ↦ b.val < p) =
                  Finset.univ.image embp := by
                ext b
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, embp]
                exact ⟨fun hb ↦ ⟨⟨b.val, hb⟩, Fin.ext rfl⟩, fun ⟨z, hz⟩ ↦ hz ▸ z.isLt⟩
              rw [hfilp, Finset.card_image_of_injective _ embp.injective, Finset.card_univ,
                Fintype.card_fin]
            rw [Finset.sum_const, hcardp, nsmul_eq_mul]
          · intro j _ hjne
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            have hij : idx ≠ j.succ.succ := fun h ↦ hjne (Fin.ext (by
              have := congrArg Fin.val h; dsimp [idx, j₀] at this ⊢; omega))
            rw [hex_tail]
            by_cases hbp : b.val < p
            · have hadj' : ¬ G'.Adj (.inr ⟨idx, a⟩) (.inr ⟨j.succ.succ, b⟩) := by
                intro h
                rcases h.2 with h1 | h2 | h3
                · rw [hpart_u] at h1; cases h1
                · rw [hpart_tail] at h2; split_ifs at h2
                · rw [hpart_u, hpart_tail] at h3
                  split_ifs at h3
                  exact Fin.succ_ne_zero _ (Option.some.inj h3).symm
              have hadj : ¬ G.Adj (.inr ⟨idx, a⟩) (.inr ⟨j.succ.succ, b⟩) := by
                simp [G, hij]
              have hdec : decide (p ≤ b.val) = false := decide_eq_false (by omega)
              simp only [hdec, ↓reduceIte, diff, adjMatrix_apply, hadj', hadj]
              ring
            · have hdec : decide (p ≤ b.val) = true := decide_eq_true (by omega)
              simp only [hdec, Bool.true_eq_false, ↓reduceIte]
          · intro hj₀_mem
            exact absurd (Finset.mem_univ j₀) hj₀_mem
        rw [hr0, hr1, hrtail]
        ring
      rw [hsum_row]
      have hxi_pos : 0 < x idx := hx_pos idx
      have hxi0 : x idx ≤ x 0 := hx0_ge idx
      have hp_lt : (p : ℝ) < (ns 0 : ℝ) := by exact_mod_cast hns0_gt
      have hmulp : (p : ℝ) * x idx < (ns 0 : ℝ) * x 0 :=
        mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hp_lt hxi0 (Nat.cast_nonneg p) (hx_pos 0)
      nlinarith
  have hT_ne : T.Nonempty := by
    by_contra hT_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hT_empty
    have h1_le3 : ns 1 ≤ 3 := by
      by_contra h1_gt3
      have hmem : (Sum.inr ⟨1, ⟨3, by omega⟩⟩ : V) ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hex_one]; exact decide_eq_true le_rfl⟩
      rw [hT_empty] at hmem
      exact Finset.notMem_empty _ hmem
    have htail_lep : ∀ j : Fin t, ns j.succ.succ ≤ p := by
      intro j
      by_contra hj_gtp
      have hmem : (Sum.inr ⟨j.succ.succ, ⟨p, by omega⟩⟩ : V) ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hex_tail]; exact decide_eq_true le_rfl⟩
      rw [hT_empty] at hmem
      exact Finset.notMem_empty _ hmem
    have hsum_split : ∑ i : Fin (t + 2), ns i =
        ns 0 + ns 1 + ∑ j : Fin t, ns j.succ.succ := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp [Fin.succ_zero_eq_one]
      ring
    have htail_sum : ∑ j : Fin t, ns j.succ.succ ≤ t * p := by
      calc ∑ j : Fin t, ns j.succ.succ ≤ ∑ _ : Fin t, p :=
            Finset.sum_le_sum fun j _ ↦ htail_lep j
        _ = t * p := by simp
    omega
  have hsum_pos_diff : 0 < ∑ u : V, ∑ v : V, diff u v := by
    have hsplit_u : ∑ u : V, ∑ v : V, diff u v =
        (∑ u ∈ T, ∑ v : V, diff u v) + (∑ u ∈ F, ∑ v : V, diff u v) := by
      simpa [T, F] using (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun u : V ↦ excess u = true) (fun u : V ↦ ∑ v : V, diff u v)).symm
    have hsplit_T : ∑ u ∈ T, ∑ v : V, diff u v =
        (∑ u ∈ T, ∑ v ∈ T, diff u v) + (∑ u ∈ T, ∑ v ∈ F, diff u v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simpa [T, F] using (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun v : V ↦ excess v = true) (fun v : V ↦ diff u v)).symm
    have hsplit_F : ∑ u ∈ F, ∑ v : V, diff u v =
        (∑ u ∈ F, ∑ v ∈ T, diff u v) + (∑ u ∈ F, ∑ v ∈ F, diff u v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simpa [T, F] using (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun v : V ↦ excess v = true) (fun v : V ↦ diff u v)).symm
    have hFF0 : ∑ u ∈ F, ∑ v ∈ F, diff u v = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
      exact hdiff_ff u v (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
    have hFT_eq : ∑ u ∈ F, ∑ v ∈ T, diff u v = ∑ u ∈ T, ∑ v ∈ F, diff u v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      exact hdiff_symm v u
    have hTT_nn : 0 ≤ ∑ u ∈ T, ∑ v ∈ T, diff u v := by
      refine Finset.sum_nonneg fun u hu ↦ Finset.sum_nonneg fun v hv ↦ ?_
      exact hdiff_tt u v (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
    have hTF_pos : 0 < ∑ u ∈ T, ∑ v ∈ F, diff u v :=
      Finset.sum_pos hrow_pos hT_ne
    linarith
  have hquad_diff : w ⬝ᵥ (G'.adjMatrix ℝ *ᵥ w) - w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) =
      ∑ u : V, ∑ v : V, diff u v := by
    simp only [dotProduct, Matrix.mulVec, diff, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  linarith

/-- **Lemma 2.4 (non-strict bound)**: for an antitone sequence `ns : Fin (t + 2) → ℕ` with
`ns 1 ≥ 3`, `ns i ≥ p ≥ 1` for all `i`, `∑ i, ns i + s = n`, and `s ≥ 1`,
`ρ(K_s ∨ (K_{n_1} ∪ ... ∪ K_{n_{t+2}})) ≤ ρ(K_s ∨ (K_{n - s - tp - 3} ∪ K_3 ∪ t K_p))`. -/
theorem adjSpectralRadius_joinCliqueUnion_le_joinCliqueWithTriangle {t s n p : ℕ}
    (hs : 1 ≤ s) (hp1 : 1 ≤ p) {ns : Fin (t + 2) → ℕ}
    (hsum : ∑ i : Fin (t + 2), ns i + s = n) (hanti : Antitone ns) (h1 : 3 ≤ ns 1)
    (hp : ∀ i : Fin (t + 2), p ≤ ns i) :
    (joinCliqueUnion s ns).adjSpectralRadius ≤
      (joinCliqueWithTriangle s (n - s - t * p - 3) t p).adjSpectralRadius := by
  have hsum_split : ∑ i : Fin (t + 2), ns i =
      ns 0 + ns 1 + ∑ j : Fin t, ns j.succ.succ := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [Fin.succ_zero_eq_one]
    ring
  have htail_ge : t * p ≤ ∑ j : Fin t, ns j.succ.succ := by
    calc t * p = ∑ _ : Fin t, p := by simp
      _ ≤ ∑ j : Fin t, ns j.succ.succ := Finset.sum_le_sum fun j _ ↦ hp _
  have h0_le : ns 0 ≤ n - s - t * p - 3 := by omega
  rcases lt_or_eq_of_le h0_le with hlt | heq0
  · exact (adjSpectralRadius_joinCliqueUnion_lt_joinCliqueWithTriangle
      hs hp1 hsum hanti h1 hp hlt).le
  · have hns_eq : ns = triangleProfile (n - s - t * p - 3) t p := by
      have h1_eq : ns 1 = 3 := by omega
      have htail_eq : ∀ j : Fin t, ns j.succ.succ = p := by
        intro j
        by_contra hj_ne
        have hj_gt : p < ns j.succ.succ := lt_of_le_of_ne (hp _) (Ne.symm hj_ne)
        have htail_gt : t * p < ∑ r : Fin t, ns r.succ.succ := by
          calc t * p = ∑ _ : Fin t, p := by simp
            _ < ∑ r : Fin t, ns r.succ.succ :=
              Finset.sum_lt_sum (fun r _ ↦ hp _) ⟨j, Finset.mem_univ j, hj_gt⟩
        omega
      ext i
      induction i using Fin.cases with
      | zero => exact heq0
      | succ i' =>
        induction i' using Fin.cases with
        | zero => exact h1_eq
        | succ j => exact htail_eq j
    subst hns_eq
    exact le_rfl

/-- **Lemma 2.4 (equality characterization)**: equality holds in Lemma 2.4 if and only if
`ns = triangleProfile (n - s - t * p - 3) t p`. -/
theorem adjSpectralRadius_joinCliqueUnion_eq_joinCliqueWithTriangle_iff {t s n p : ℕ}
    (hs : 1 ≤ s) (hp1 : 1 ≤ p) {ns : Fin (t + 2) → ℕ}
    (hsum : ∑ i : Fin (t + 2), ns i + s = n) (hanti : Antitone ns) (h1 : 3 ≤ ns 1)
    (hp : ∀ i : Fin (t + 2), p ≤ ns i) :
    (joinCliqueUnion s ns).adjSpectralRadius =
        (joinCliqueWithTriangle s (n - s - t * p - 3) t p).adjSpectralRadius ↔
      ns = triangleProfile (n - s - t * p - 3) t p := by
  constructor
  · intro heq
    have hsum_split : ∑ i : Fin (t + 2), ns i =
        ns 0 + ns 1 + ∑ j : Fin t, ns j.succ.succ := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp [Fin.succ_zero_eq_one]
      ring
    have htail_ge : t * p ≤ ∑ j : Fin t, ns j.succ.succ := by
      calc t * p = ∑ _ : Fin t, p := by simp
        _ ≤ ∑ j : Fin t, ns j.succ.succ := Finset.sum_le_sum fun j _ ↦ hp _
    have h0_le : ns 0 ≤ n - s - t * p - 3 := by omega
    have heq0 : ns 0 = n - s - t * p - 3 := by
      rcases lt_or_eq_of_le h0_le with hlt | h0eq
      · exact absurd heq (ne_of_lt
          (adjSpectralRadius_joinCliqueUnion_lt_joinCliqueWithTriangle hs hp1 hsum hanti h1 hp hlt))
      · exact h0eq
    have h1_eq : ns 1 = 3 := by omega
    have htail_eq : ∀ j : Fin t, ns j.succ.succ = p := by
      intro j
      by_contra hj_ne
      have hj_gt : p < ns j.succ.succ := lt_of_le_of_ne (hp _) (Ne.symm hj_ne)
      have htail_gt : t * p < ∑ r : Fin t, ns r.succ.succ := by
        calc t * p = ∑ _ : Fin t, p := by simp
          _ < ∑ r : Fin t, ns r.succ.succ :=
            Finset.sum_lt_sum (fun r _ ↦ hp _) ⟨j, Finset.mem_univ j, hj_gt⟩
      omega
    ext i
    induction i using Fin.cases with
    | zero => exact heq0
    | succ i' =>
      induction i' using Fin.cases with
      | zero => exact h1_eq
      | succ j => exact htail_eq j
  · rintro rfl
    rfl

/-- **Lemma 2.3**: special case `p = 1` of Lemma 2.4 comparing
`K_s ∨ (K_{n_1} ∪ ... ∪ K_{n_{t+2}})` against `K_s ∨ (K_{n - s - t - 3} ∪ K_3 ∪ t K_1)`. -/
theorem adjSpectralRadius_joinCliqueUnion_lt_one {t s n : ℕ}
    (hs : 1 ≤ s) {ns : Fin (t + 2) → ℕ}
    (hsum : ∑ i : Fin (t + 2), ns i + s = n) (hanti : Antitone ns) (h1 : 3 ≤ ns 1)
    (hp : ∀ i : Fin (t + 2), 1 ≤ ns i) (hlt : ns 0 < n - s - t - 3) :
    (joinCliqueUnion s ns).adjSpectralRadius <
      (joinCliqueWithTriangle s (n - s - t - 3) t 1).adjSpectralRadius := by
  have h := adjSpectralRadius_joinCliqueUnion_lt_joinCliqueWithTriangle
    hs le_rfl hsum hanti h1 hp (by simpa [mul_one] using hlt)
  rwa [mul_one] at h

end Lemma24AndSection1

end Papers.arxiv_2605_27173
