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

public import Papers.arxiv_2602_11975.StrassenRankCircuit
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.AllFields
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.VNP
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.MainTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grid graph tensors and the permanent-to-grid reduction

This module formalizes:

* `GridEdge`, `gridGraph`: the `m × n` grid graph and its 4-matching decomposition.
* `cor_submult_grid`: Corollary 4.3 (`main.tex:998-1002`) — under submultiplicativity on
  `m * n`-mode tensors, `C(T_{b · G_{m,n}, N}) ≤ 16 m^4 n^4 N^{4 b}`.
* `permTensor`: the `n × n` permanent tensor `per_n ∈ (F^n)^{⊗ n}` and its exact identification
  with `Cslib.Circuits.Arithmetic.permFamily F`.
* `lem_per_from_grid`: Lemma 4.4 (`main.tex:1068-1166`) — `per_n` is a projection of
  `T_{G_{n+2, n+2}, 2}`.
* `thm_not_forall_submult_via_grid`: unconditional refutation of universal submultiplicativity
  `∀ d, IsSubmultOn F d` over every field `F` of characteristic `≠ 2`.
-/

public section

namespace Papers.arxiv_2602_11975

open Finset MvPolynomial

/-! ### The `m × n` grid graph and its 4-matching decomposition -/

/-- Edges of the `m × n` grid graph on vertices `Fin m × Fin n`. -/
inductive GridEdge (m n : ℕ) : Type
  | horiz (i : Fin m) (j : Fin (n - 1))
  | vert (i : Fin (m - 1)) (j : Fin n)
  deriving DecidableEq

/-- Equivalence between `GridEdge m n` and the sum of horizontal and vertical edge indices. -/
@[expose] def gridEdgeEquiv (m n : ℕ) :
    GridEdge m n ≃ (Fin m × Fin (n - 1)) ⊕ (Fin (m - 1) × Fin n) where
  toFun
    | .horiz i j => Sum.inl (i, j)
    | .vert i j => Sum.inr (i, j)
  invFun
    | Sum.inl (i, j) => .horiz i j
    | Sum.inr (i, j) => .vert i j
  left_inv e := by cases e <;> rfl
  right_inv s := by rcases s with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl

instance instFintypeGridEdge (m n : ℕ) : Fintype (GridEdge m n) :=
  Fintype.ofEquiv _ (gridEdgeEquiv m n).symm

/-- The simple `m × n` grid graph `G_{m, n}` on `Fin m × Fin n`. -/
@[expose, simps u v] def gridGraph (m n : ℕ) : FinMultigraph (Fin m × Fin n) (GridEdge m n) where
  u
    | .horiz i j => (i, ⟨j.1, by have := j.2; omega⟩)
    | .vert i j => (⟨i.1, by have := i.2; omega⟩, j)
  v
    | .horiz i j => (i, ⟨j.1 + 1, by have := j.2; omega⟩)
    | .vert i j => (⟨i.1 + 1, by have := i.2; omega⟩, j)
  loopless e h := by
    cases e with
    | horiz i j =>
      have := congrArg (fun p : Fin m × Fin n => p.2.1) h
      dsimp at this; omega
    | vert i j =>
      have := congrArg (fun p : Fin m × Fin n => p.1.1) h
      dsimp at this; omega

/-- Proper 4-edge-coloring of the `m × n` grid graph by orientation and parity. -/
@[expose] def gridEdgeColor {m n : ℕ} : GridEdge m n → Fin 4
  | .horiz _ j => if j.1 % 2 = 0 then 0 else 1
  | .vert i _ => if i.1 % 2 = 0 then 2 else 3

/-- The `c`-th color class (`c : Fin 4`) of `gridGraph m n`, forming a simple matching. -/
@[expose] def gridMatch (m n : ℕ) (c : Fin 4) :
    FinMultigraph (Fin m × Fin n) {e : GridEdge m n // gridEdgeColor e = c} where
  u e := (gridGraph m n).u e.1
  v e := (gridGraph m n).v e.1
  loopless e := (gridGraph m n).loopless e.1

private theorem gridMatch_isSimpleMatching (m n : ℕ) (c : Fin 4) :
    (gridMatch m n c).IsSimpleMatching := by
  intro ⟨x, y⟩
  refine Fintype.card_le_one_iff.mpr fun ⟨⟨e₁, hc₁⟩, he₁⟩ ⟨⟨e₂, hc₂⟩, he₂⟩ => ?_
  apply Subtype.ext; apply Subtype.ext
  have hmem : ∀ (e : GridEdge m n) (he : (gridGraph m n).u e = (x, y) ∨
      (gridGraph m n).v e = (x, y)),
      match e with
      | .horiz i j => i = x ∧ (j.1 = y.1 ∨ j.1 + 1 = y.1)
      | .vert i j => j = y ∧ (i.1 = x.1 ∨ i.1 + 1 = x.1) := by
    intro e he
    cases e with
    | horiz i j =>
      rcases he with h | h
      · exact ⟨congrArg Prod.fst h, Or.inl (congrArg (fun p : Fin m × Fin n => p.2.1) h)⟩
      · exact ⟨congrArg Prod.fst h, Or.inr (congrArg (fun p : Fin m × Fin n => p.2.1) h)⟩
    | vert i j =>
      rcases he with h | h
      · exact ⟨congrArg Prod.snd h, Or.inl (congrArg (fun p : Fin m × Fin n => p.1.1) h)⟩
      · exact ⟨congrArg Prod.snd h, Or.inr (congrArg (fun p : Fin m × Fin n => p.1.1) h)⟩
  have h1 := hmem e₁ he₁
  have h2 := hmem e₂ he₂
  cases e₁ with
  | horiz i₁ j₁ =>
    cases e₂ with
    | horiz i₂ j₂ =>
      dsimp only at h1 h2
      have hcol : (if j₁.1 % 2 = 0 then (0 : Fin 4) else 1) =
          (if j₂.1 % 2 = 0 then (0 : Fin 4) else 1) := hc₁.trans hc₂.symm
      have hpar : j₁.1 % 2 = j₂.1 % 2 := by
        split_ifs at hcol with hp1 hp2
        · omega
        · exact absurd hcol (by decide)
        · exact absurd hcol (by decide)
        · omega
      have hj : j₁ = j₂ := Fin.ext (by omega)
      change GridEdge.horiz i₁ j₁ = GridEdge.horiz i₂ j₂
      rw [h1.1, ← h2.1, hj]
    | vert i₂ j₂ =>
      exfalso
      have hcol : (if j₁.1 % 2 = 0 then (0 : Fin 4) else 1) =
          (if i₂.1 % 2 = 0 then (2 : Fin 4) else 3) := hc₁.trans hc₂.symm
      split_ifs at hcol <;> exact absurd hcol (by decide)
  | vert i₁ j₁ =>
    cases e₂ with
    | horiz i₂ j₂ =>
      exfalso
      have hcol : (if i₁.1 % 2 = 0 then (2 : Fin 4) else 3) =
          (if j₂.1 % 2 = 0 then (0 : Fin 4) else 1) := hc₁.trans hc₂.symm
      split_ifs at hcol <;> exact absurd hcol (by decide)
    | vert i₂ j₂ =>
      dsimp only at h1 h2
      have hcol : (if i₁.1 % 2 = 0 then (2 : Fin 4) else 3) =
          (if i₂.1 % 2 = 0 then (2 : Fin 4) else 3) := hc₁.trans hc₂.symm
      have hpar : i₁.1 % 2 = i₂.1 % 2 := by
        split_ifs at hcol with hp1 hp2
        · omega
        · exact absurd hcol (by decide)
        · exact absurd hcol (by decide)
        · omega
      have hi : i₁ = i₂ := Fin.ext (by omega)
      change GridEdge.vert i₁ j₁ = GridEdge.vert i₂ j₂
      rw [h1.1, ← h2.1, hi]

private theorem gridMatch_smul_isMultiMatching (m n b : ℕ) (c : Fin 4) :
    ((gridMatch m n c).smul b).IsMultiMatching b := by
  refine ⟨{e : GridEdge m n // gridEdgeColor e = c}, inferInstance, inferInstance,
    gridMatch m n c, gridMatch_isSimpleMatching m n c, Prod.snd, fun _ => rfl, fun e₀ => ?_⟩
  have hset : (Finset.univ.filter fun p : Fin b × {e : GridEdge m n // gridEdgeColor e = c} =>
      p.2 = e₀) = Finset.univ.image (fun r : Fin b => (r, e₀)) := by
    ext ⟨r, e⟩; simp [eq_comm]
  rw [hset, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), Finset.card_univ,
    Fintype.card_fin]

private theorem gridGraph_smul_isIso_sum (m n b : ℕ) :
    ((gridGraph m n).smul b).IsIso
      (FinMultigraph.sum fun c : Fin 4 => (gridMatch m n c).smul b) := by
  refine ⟨Equiv.refl _,
    { toFun := fun ⟨r, e⟩ => ⟨gridEdgeColor e, (r, ⟨e, rfl⟩)⟩
      invFun := fun ⟨_, (r, ⟨e, _⟩)⟩ => (r, e)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨c, (r, ⟨e, hc⟩)⟩ => by
        subst hc; rfl },
    fun ⟨_, _⟩ => rfl⟩

/-- Corollary 4.3 (`cor:submult-grid`, `main.tex:998-1002`): for the `m × n` grid `G` with edge
multiplicity `b` and `N ≥ 1`, if circuit complexity is submultiplicative on `m * n`-mode tensors,
then `C(T_{b · G, N}) ≤ 16 * m ^ 4 * n ^ 4 * N ^ (4 * b)`. -/
theorem cor_submult_grid (F : Type*) [CommSemiring F] (m n b N : ℕ) (hN : 1 ≤ N)
    (hSub : IsSubmultOn F (m * n)) :
    circuitComplexity (graphTensor F ((gridGraph m n).smul b) N) ≤
      16 * m ^ 4 * n ^ 4 * N ^ (4 * b) := by
  have heq := circuitComplexity_eq_of_isEquiv
    (lem_graph_tensor_iso F (gridGraph_smul_isIso_sum m n b) N)
  rw [heq]
  have hcard : Fintype.card (Fin m × Fin n) = m * n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hgen := lem_submult_general F (fun c : Fin 4 => (gridMatch m n c).smul b)
    (by omega : 1 ≤ 4) (gridMatch_smul_isMultiMatching m n b) hN (by rwa [hcard])
  rw [hcard] at hgen
  calc circuitComplexity (graphTensor F (FinMultigraph.sum fun c : Fin 4 =>
          (gridMatch m n c).smul b) N)
      ≤ 2 ^ 4 * (m * n) ^ 4 * N ^ (4 * b) := hgen
    _ = 16 * m ^ 4 * n ^ 4 * N ^ (4 * b) := by ring

/-! ### The `n × n` permanent tensor and its Cslib bridge -/

/-- The `n × n` permanent tensor `per_n ∈ (F^n)^{⊗ n}`: its entry at `f : Fin n → Fin n` is `1`
if `f` is bijective and `0` otherwise. -/
@[expose] noncomputable def permTensor (F : Type*) [CommSemiring F] (n : ℕ) :
    UniformTensor F n n := by
  classical
  exact fun f => if Function.Bijective f then 1 else 0

/-- Polynomial expansion of the permanent tensor: `per_n = ∑_{π ∈ S_n} ∏_{i : Fin n} X_{i, π(i)}`.
-/
theorem toMvPolynomial_permTensor (F : Type*) [CommSemiring F] (n : ℕ) :
    (permTensor F n).toMvPolynomial =
      ∑ π : Equiv.Perm (Fin n), ∏ i : Fin n,
        MvPolynomial.X (R := F) (⟨i, π i⟩ : Σ _ : Fin n, Fin n) := by
  classical
  rw [Tensor.toMvPolynomial_eq_sum]
  let bijSet : Finset (Fin n → Fin n) := Finset.univ.filter Function.Bijective
  rw [← Finset.sum_subset (Finset.subset_univ bijSet)]
  · refine Finset.sum_bij (s := bijSet) (t := Finset.univ)
      (fun f hf => Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
      (fun _ _ => Finset.mem_univ _)
      (fun f₁ _ f₂ _ h => by funext i; exact congrArg (fun e : Equiv.Perm (Fin n) => e i) h)
      (fun π _ => ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.bijective⟩,
        Equiv.ext fun _ => rfl⟩)
      (fun f hf => ?_)
    have hbij : Function.Bijective f := (Finset.mem_filter.mp hf).2
    have hval : permTensor F n f = 1 := by
      unfold permTensor; exact ite_eq_left_iff.mpr fun h => absurd hbij h
    rw [hval, map_one, one_mul]
    rfl
  · intro f _ hf
    have hnot : ¬ Function.Bijective f := fun h => hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hval : permTensor F n f = 0 := by
      unfold permTensor; exact ite_eq_right_iff.mpr fun h => absurd h hnot
    rw [hval, map_zero, zero_mul]

/-- Renaming the variables `⟨i, j⟩` of `(permTensor F n).toMvPolynomial` to row-major indices
`finProdFinEquiv (i, j)` recovers `Cslib.Circuits.Arithmetic.permFamily F`. -/
theorem rename_permTensor_eq_permFamily (F : Type*) [CommSemiring F] (n : ℕ) :
    MvPolynomial.rename (fun p : Σ _ : Fin n, Fin n => finProdFinEquiv (p.1, p.2))
      (permTensor F n).toMvPolynomial = (Cslib.Circuits.Arithmetic.permFamily F).poly n := by
  change MvPolynomial.rename _ (permTensor F n).toMvPolynomial =
    (Cslib.Circuits.Arithmetic.genericMatrix F n).permanent
  rw [toMvPolynomial_permTensor, Matrix.permanent, map_sum]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun π => ?_
  rw [map_prod]
  refine Fintype.prod_equiv π _ _ fun i => ?_
  simp [Cslib.Circuits.Arithmetic.genericMatrix]

/-- Every circuit complexity bound for `permTensor F n` yields a `ComputedWithin` node bound for
`(Cslib.Circuits.Arithmetic.permFamily F).poly n`. -/
theorem computedWithin_permFamily_of_circuitComplexity (F : Type*) [CommSemiring F] (n : ℕ) :
    Cslib.Circuits.Arithmetic.ComputedWithin ((Cslib.Circuits.Arithmetic.permFamily F).poly n)
      (5 * circuitComplexity (permTensor F n) + 2) := by
  obtain ⟨C, hEval, hSize⟩ := exists_opt_arithCircuit (permTensor F n).toMvPolynomial
  have hcw : Cslib.Circuits.Arithmetic.ComputedWithin (permTensor F n).toMvPolynomial
      (5 * C.size + 2) := hEval ▸ C.to_computedWithin
  rw [hSize] at hcw
  rw [← rename_permTensor_eq_permFamily F n]
  exact hcw.rename _

/-! ### Reduction from the permanent to the `(n + 2) × (n + 2)` grid (`lem:per-from-grid`) -/

private theorem monotone_fin2_le_trans {n : ℕ} (g : Fin (n + 1) → Fin 2)
    (hmono : ∀ j : Fin n, g ⟨j.1, by omega⟩ ≤ g ⟨j.1 + 1, by omega⟩) :
    ∀ a b : Fin (n + 1), a.1 ≤ b.1 → g a ≤ g b := by
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
    have : a = b := Fin.ext (by omega)
    rw [this]
  | succ d ih =>
    have hb_lt : b.1 < n + 1 := b.2
    have hprev : a.1 + d < n + 1 := by omega
    have hstep : g ⟨a.1 + d, hprev⟩ ≤ g ⟨a.1 + d + 1, by omega⟩ :=
      hmono ⟨a.1 + d, by omega⟩
    have hb : (⟨a.1 + d + 1, by omega⟩ : Fin (n + 1)) = b := Fin.ext (by dsimp; omega)
    rw [hb] at hstep
    exact (ih ⟨a.1 + d, hprev⟩ (by dsimp; omega) rfl).trans hstep

private theorem monotone_fin2_unique_step {n : ℕ} (g : Fin (n + 1) → Fin 2)
    (h0 : g ⟨0, by omega⟩ = 0) (hn : g ⟨n, by omega⟩ = 1)
    (hmono : ∀ j : Fin n, g ⟨j.1, by omega⟩ ≤ g ⟨j.1 + 1, by omega⟩) :
    ∃! p : Fin n, g ⟨p.1, by omega⟩ = 0 ∧ g ⟨p.1 + 1, by omega⟩ = 1 := by
  have hle_trans := monotone_fin2_le_trans g hmono
  have hex : ∃ p : Fin n, g ⟨p.1, by omega⟩ = 0 ∧ g ⟨p.1 + 1, by omega⟩ = 1 := by
    by_contra hno
    push Not at hno
    have hall : ∀ k : ℕ, (hk : k ≤ n) → g ⟨k, by omega⟩ = 0 := by
      intro k
      induction k with
      | zero => intro _; exact h0
      | succ k ih =>
        intro hk
        have hprev : g ⟨k, by omega⟩ = 0 := ih (by omega)
        have hne1 : g ⟨k + 1, by omega⟩ ≠ 1 := hno ⟨k, by omega⟩ hprev
        have hlt2 := (g ⟨k + 1, by omega⟩).2
        apply Fin.ext; change (g ⟨k + 1, by omega⟩).1 = 0
        have : (g ⟨k + 1, by omega⟩).1 ≠ 1 := fun h => hne1 (Fin.ext h)
        omega
    have hcontra := hall n le_rfl
    rw [hn] at hcontra
    exact absurd hcontra (by decide)
  rcases hex with ⟨p, hp0, hp1⟩
  refine ⟨p, ⟨hp0, hp1⟩, fun q ⟨hq0, hq1⟩ => ?_⟩
  by_contra hne
  have hval : q.1 ≠ p.1 := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have hle := hle_trans ⟨q.1 + 1, by omega⟩ ⟨p.1, by omega⟩ (by dsimp; omega)
    rw [hq1, hp0] at hle
    exact absurd hle (by decide)
  · have hle := hle_trans ⟨p.1 + 1, by omega⟩ ⟨q.1, by omega⟩ (by dsimp; omega)
    rw [hp1, hq0] at hle
    exact absurd hle (by decide)

private theorem monotone_fin2_formula {n : ℕ} (g : Fin (n + 1) → Fin 2)
    (hmono : ∀ j : Fin n, g ⟨j.1, by omega⟩ ≤ g ⟨j.1 + 1, by omega⟩)
    {p : Fin n} (hp0 : g ⟨p.1, by omega⟩ = 0) (hp1 : g ⟨p.1 + 1, by omega⟩ = 1) :
    ∀ k : Fin (n + 1), g k = if p.1 + 1 ≤ k.1 then 1 else 0 := by
  have hle_trans := monotone_fin2_le_trans g hmono
  intro k
  split_ifs with hk
  · have hle := hle_trans ⟨p.1 + 1, by omega⟩ k (by dsimp; omega)
    rw [hp1] at hle
    have hklt := (g k).2
    have hle' : 1 ≤ (g k).1 := hle
    exact Fin.ext (by omega)
  · have hle := hle_trans k ⟨p.1, by omega⟩ (by dsimp; omega)
    rw [hp0] at hle
    have hle' : (g k).1 ≤ 0 := hle
    exact Fin.ext (by omega)

/-- The canonical valid grid-edge assignment induced by a permutation `π : Equiv.Perm (Fin n)`. -/
private def validPermGridAssign {n : ℕ} (π : Equiv.Perm (Fin n)) :
    GridEdge (n + 2) (n + 2) → Fin 2
  | .horiz i j =>
    if h0 : i.1 = 0 then 0
    else if h : i.1 ≤ n then
      if (π ⟨i.1 - 1, by omega⟩).1 + 1 ≤ j.1 then 1 else 0
    else 1
  | .vert i j =>
    if h0 : j.1 = 0 then 0
    else if h : j.1 ≤ n then
      if (π.symm ⟨j.1 - 1, by omega⟩).1 + 1 ≤ i.1 then 1 else 0
    else 1

/-- Incident edge helper: horizontal edge entering `(i, j)` from the left (`0 < j`). -/
@[expose] def gridLeftInc {m n : ℕ} (i : Fin m) (j : Fin n) (hj : 0 < j.1) :
    (gridGraph m n).Incident (i, j) :=
  ⟨.horiz i ⟨j.1 - 1, by have := j.2; omega⟩,
    Or.inr (Prod.ext rfl (Fin.ext (by simp [gridGraph]; omega)))⟩

/-- Incident edge helper: horizontal edge leaving `(i, j)` to the right (`j + 1 < n`). -/
@[expose] def gridRightInc {m n : ℕ} (i : Fin m) (j : Fin n) (hj : j.1 + 1 < n) :
    (gridGraph m n).Incident (i, j) :=
  ⟨.horiz i ⟨j.1, by omega⟩, Or.inl (Prod.ext rfl (Fin.ext rfl))⟩

/-- Incident edge helper: vertical edge entering `(i, j)` from above (`0 < i`). -/
@[expose] def gridTopInc {m n : ℕ} (i : Fin m) (j : Fin n) (hi : 0 < i.1) :
    (gridGraph m n).Incident (i, j) :=
  ⟨.vert ⟨i.1 - 1, by have := i.2; omega⟩ j,
    Or.inr (Prod.ext (Fin.ext (by simp [gridGraph]; omega)) rfl)⟩

/-- Incident edge helper: vertical edge leaving `(i, j)` below (`i + 1 < m`). -/
@[expose] def gridBotInc {m n : ℕ} (i : Fin m) (j : Fin n) (hi : i.1 + 1 < m) :
    (gridGraph m n).Incident (i, j) :=
  ⟨.vert ⟨i.1, by omega⟩ j, Or.inl (Prod.ext (Fin.ext rfl) rfl)⟩

@[simp] theorem gridLeftInc_val {m n : ℕ} (i : Fin m) (j : Fin n) (hj : 0 < j.1) :
    (gridLeftInc i j hj).1 = .horiz i ⟨j.1 - 1, by have := j.2; omega⟩ := rfl

@[simp] theorem gridRightInc_val {m n : ℕ} (i : Fin m) (j : Fin n) (hj : j.1 + 1 < n) :
    (gridRightInc i j hj).1 = .horiz i ⟨j.1, by omega⟩ := rfl

@[simp] theorem gridTopInc_val {m n : ℕ} (i : Fin m) (j : Fin n) (hi : 0 < i.1) :
    (gridTopInc i j hi).1 = .vert ⟨i.1 - 1, by have := i.2; omega⟩ j := rfl

@[simp] theorem gridBotInc_val {m n : ℕ} (i : Fin m) (j : Fin n) (hi : i.1 + 1 < m) :
    (gridBotInc i j hi).1 = .vert ⟨i.1, by omega⟩ j := rfl

/-- Value of the holographic signature at coordinates `(i, j)` given `(t, b, l, r)` bits. -/
def permGridSubVal (F : Type*) [CommSemiring F] (n i j : ℕ) (t b l r : Fin 2) :
    F ⊕ (Σ _ : Fin n, Fin n) :=
  if hi1 : 1 ≤ i ∧ i ≤ n then
    if hj1 : 1 ≤ j ∧ j ≤ n then
      if t = b ∧ l = r then Sum.inl (1 : F)
      else if t = 0 ∧ l = 0 ∧ r = 1 ∧ b = 1 then
        Sum.inr ⟨⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩⟩
      else Sum.inl (0 : F)
    else if j = 0 then
      if t = 0 ∧ b = 0 ∧ r = 0 then Sum.inl (1 : F) else Sum.inl (0 : F)
    else
      if t = 1 ∧ b = 1 ∧ l = 1 then Sum.inl (1 : F) else Sum.inl (0 : F)
  else if i = 0 then
    if j = 0 then
      if r = 0 ∧ b = 0 then Sum.inl (1 : F) else Sum.inl (0 : F)
    else if j ≤ n then
      if l = 0 ∧ r = 0 ∧ b = 0 then Sum.inl (1 : F) else Sum.inl (0 : F)
    else
      if l = 0 ∧ b = 1 then Sum.inl (1 : F) else Sum.inl (0 : F)
  else
    if j = 0 then
      if r = 1 ∧ t = 0 then Sum.inl (1 : F) else Sum.inl (0 : F)
    else if j ≤ n then
      if l = 1 ∧ r = 1 ∧ t = 1 then Sum.inl (1 : F) else Sum.inl (0 : F)
    else
      if l = 1 ∧ t = 1 then Sum.inl (1 : F) else Sum.inl (0 : F)

/-- Nonzero entries of `permGridSubVal` are monotone (`t ≤ b` and `l ≤ r`) under the virtual outer
boundary (`t = 0` at `i = 0`, `b = 1` at `i = n + 1`, `l = 0` at `j = 0`, `r = 1` at `j = n + 1`).
-/
theorem permGridSubVal_mono {F : Type*} [CommSemiring F] {n i j : ℕ} {t b l r : Fin 2}
    (ht0 : i = 0 → t = 0) (hb1 : n + 1 ≤ i → b = 1)
    (hl0 : j = 0 → l = 0) (hr1 : n + 1 ≤ j → r = 1)
    (hne : permGridSubVal F n i j t b l r ≠ Sum.inl (0 : F)) :
    t ≤ b ∧ l ≤ r := by
  unfold permGridSubVal at hne
  split_ifs at hne with hi1 hj1 h1 h2 hj0 h3 h4 hi0 hj0' h5 hjle h6 h7 hj0'' h8 hjle' h9 h10
  · exact ⟨le_of_eq h1.1, le_of_eq h1.2⟩
  · rcases h2 with ⟨rfl, rfl, rfl, rfl⟩; decide
  · exact absurd rfl hne
  · rcases h3 with ⟨rfl, rfl, rfl⟩; rw [hl0 hj0]; decide
  · exact absurd rfl hne
  · rcases h4 with ⟨rfl, rfl, rfl⟩; rw [hr1 (by omega)]; decide
  · exact absurd rfl hne
  · rcases h5 with ⟨rfl, rfl⟩; rw [ht0 hi0, hl0 hj0']; decide
  · exact absurd rfl hne
  · rcases h6 with ⟨rfl, rfl, rfl⟩; rw [ht0 hi0]; decide
  · exact absurd rfl hne
  · rcases h7 with ⟨rfl, rfl⟩; rw [ht0 hi0, hr1 (by omega)]; decide
  · exact absurd rfl hne
  · rcases h8 with ⟨rfl, rfl⟩; rw [hb1 (by omega), hl0 hj0'']; decide
  · exact absurd rfl hne
  · rcases h9 with ⟨rfl, rfl, rfl⟩; rw [hb1 (by omega)]; decide
  · exact absurd rfl hne
  · rcases h10 with ⟨rfl, rfl⟩; rw [hb1 (by omega), hr1 (by omega)]; decide
  · exact absurd rfl hne

private theorem permGridSubVal_interior (F : Type*) [CommSemiring F] {n i j : ℕ}
    (hi : 1 ≤ i ∧ i ≤ n) (hj : 1 ≤ j ∧ j ≤ n) (t b l r : Fin 2) :
    permGridSubVal F n i j t b l r =
      if t = b ∧ l = r then Sum.inl (1 : F)
      else if t = 0 ∧ l = 0 ∧ r = 1 ∧ b = 1 then
        Sum.inr ⟨⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩⟩
      else Sum.inl (0 : F) := by
  unfold permGridSubVal; simp only [hi, hj, and_self, ↓reduceDIte]

private theorem permGridSubVal_left (F : Type*) [CommSemiring F] {n i : ℕ}
    (hi : 1 ≤ i ∧ i ≤ n) (t b l r : Fin 2) :
    permGridSubVal F n i 0 t b l r =
      if t = 0 ∧ b = 0 ∧ r = 0 then Sum.inl (1 : F) else Sum.inl (0 : F) := by
  unfold permGridSubVal
  have hj : ¬ (1 ≤ (0 : ℕ) ∧ (0 : ℕ) ≤ n) := by omega
  simp only [hi, hj, and_self, ↓reduceDIte, ↓reduceIte]

private theorem permGridSubVal_right (F : Type*) [CommSemiring F] {n i : ℕ}
    (hi : 1 ≤ i ∧ i ≤ n) (t b l r : Fin 2) :
    permGridSubVal F n i (n + 1) t b l r =
      if t = 1 ∧ b = 1 ∧ l = 1 then Sum.inl (1 : F) else Sum.inl (0 : F) := by
  unfold permGridSubVal
  have hj : ¬ (1 ≤ n + 1 ∧ n + 1 ≤ n) := by omega
  have hne : ¬ (n + 1 = 0) := by omega
  simp only [hi, hj, hne, and_self, ↓reduceDIte, ↓reduceIte]

private theorem permGridSubVal_top (F : Type*) [CommSemiring F] {n j : ℕ}
    (hj : 1 ≤ j ∧ j ≤ n) (t b l r : Fin 2) :
    permGridSubVal F n 0 j t b l r =
      if l = 0 ∧ r = 0 ∧ b = 0 then Sum.inl (1 : F) else Sum.inl (0 : F) := by
  unfold permGridSubVal
  have hi : ¬ (1 ≤ (0 : ℕ) ∧ (0 : ℕ) ≤ n) := by omega
  have hj0 : ¬ (j = 0) := by omega
  simp only [hi, hj0, hj.2, ↓reduceDIte, ↓reduceIte]

private theorem permGridSubVal_bot (F : Type*) [CommSemiring F] {n j : ℕ}
    (hj : 1 ≤ j ∧ j ≤ n) (t b l r : Fin 2) :
    permGridSubVal F n (n + 1) j t b l r =
      if l = 1 ∧ r = 1 ∧ t = 1 then Sum.inl (1 : F) else Sum.inl (0 : F) := by
  unfold permGridSubVal
  have hi : ¬ (1 ≤ n + 1 ∧ n + 1 ≤ n) := by omega
  have hi0 : ¬ (n + 1 = 0) := by omega
  have hj0 : ¬ (j = 0) := by omega
  simp only [hi, hi0, hj0, hj.2, ↓reduceDIte, ↓reduceIte]

private theorem permGridSubVal_tl (F : Type*) [CommSemiring F] (n : ℕ) (t b l r : Fin 2) :
    permGridSubVal F n 0 0 t b l r =
      if r = 0 ∧ b = 0 then Sum.inl (1 : F) else Sum.inl (0 : F) := by
  unfold permGridSubVal
  have hi : ¬ (1 ≤ (0 : ℕ) ∧ (0 : ℕ) ≤ n) := by omega
  simp only [hi, ↓reduceDIte, ↓reduceIte]

private theorem permGridSubVal_tr (F : Type*) [CommSemiring F] (n : ℕ) (t b l r : Fin 2) :
    permGridSubVal F n 0 (n + 1) t b l r =
      if l = 0 ∧ b = 1 then Sum.inl (1 : F) else Sum.inl (0 : F) := by
  unfold permGridSubVal
  have hi : ¬ (1 ≤ (0 : ℕ) ∧ (0 : ℕ) ≤ n) := by omega
  have hj0 : ¬ (n + 1 = 0) := by omega
  have hjle : ¬ (n + 1 ≤ n) := by omega
  simp only [hi, hj0, hjle, ↓reduceDIte, ↓reduceIte]

private theorem permGridSubVal_bl (F : Type*) [CommSemiring F] (n : ℕ) (t b l r : Fin 2) :
    permGridSubVal F n (n + 1) 0 t b l r =
      if r = 1 ∧ t = 0 then Sum.inl (1 : F) else Sum.inl (0 : F) := by
  unfold permGridSubVal
  have hi : ¬ (1 ≤ n + 1 ∧ n + 1 ≤ n) := by omega
  have hi0 : ¬ (n + 1 = 0) := by omega
  simp only [hi, hi0, ↓reduceDIte, ↓reduceIte]

private theorem permGridSubVal_br (F : Type*) [CommSemiring F] (n : ℕ) (t b l r : Fin 2) :
    permGridSubVal F n (n + 1) (n + 1) t b l r =
      if l = 1 ∧ t = 1 then Sum.inl (1 : F) else Sum.inl (0 : F) := by
  unfold permGridSubVal
  have hi0 : ¬ (n + 1 = 0) := by omega
  have hjle : ¬ (n + 1 ≤ n) := by omega
  simp only [hi0, hjle, and_false, ↓reduceDIte, ↓reduceIte]

/-- The holographic vertex signature substitution for `lem_per_from_grid` (`main.tex:1086-1163`). -/
@[expose] def permGridSub (F : Type*) [CommSemiring F] (n : ℕ) :
    SimpleSub F (fun _ : Fin n => Fin n)
      (fun x : Fin (n + 2) × Fin (n + 2) => (gridGraph (n + 2) (n + 2)).Incident x → Fin 2) :=
  fun ⟨⟨i, j⟩, g⟩ =>
    let t : Fin 2 := if hi : 0 < i.1 then g (gridTopInc i j hi) else 0
    let b : Fin 2 := if hi : i.1 + 1 < n + 2 then g (gridBotInc i j hi) else 1
    let l : Fin 2 := if hj : 0 < j.1 then g (gridLeftInc i j hj) else 0
    let r : Fin 2 := if hj : j.1 + 1 < n + 2 then g (gridRightInc i j hj) else 1
    permGridSubVal F n i.1 j.1 t b l r

private theorem permGridSubVal_inr_fst {F : Type*} [CommSemiring F] {n i j : ℕ}
    {t b l r : Fin 2} {k x : Fin n}
    (h : permGridSubVal F n i j t b l r = Sum.inr ⟨k, x⟩) : k.1 = i - 1 := by
  unfold permGridSubVal at h
  split_ifs at h
  cases h
  rfl

private theorem validPermGridAssign_eval_interior (F : Type*) [CommSemiring F] {n : ℕ}
    (π : Equiv.Perm (Fin n)) (i j : Fin (n + 2))
    (hi1 : 1 ≤ i.1 ∧ i.1 ≤ n) (hj1 : 1 ≤ j.1 ∧ j.1 ≤ n) :
    permGridSub F n ⟨(i, j), fun e => validPermGridAssign π e.1⟩ =
      if π ⟨i.1 - 1, by omega⟩ = ⟨j.1 - 1, by omega⟩ then
        Sum.inr ⟨⟨i.1 - 1, by omega⟩, ⟨j.1 - 1, by omega⟩⟩
      else Sum.inl (1 : F) := by
  have hipos : 0 < i.1 := by omega
  have hiN : i.1 + 1 < n + 2 := by omega
  have hjpos : 0 < j.1 := by omega
  have hjN : j.1 + 1 < n + 2 := by omega
  have hine0 : ¬ i.1 = 0 := by omega
  have hjne0 : ¬ j.1 = 0 := by omega
  have htop : validPermGridAssign π (gridTopInc i j hipos).1 =
      if (π.symm ⟨j.1 - 1, by omega⟩).1 + 1 ≤ i.1 - 1 then 1 else 0 := by
    simp [validPermGridAssign, gridTopInc, hjne0, hj1.2]
  have hbot : validPermGridAssign π (gridBotInc i j hiN).1 =
      if (π.symm ⟨j.1 - 1, by omega⟩).1 + 1 ≤ i.1 then 1 else 0 := by
    simp [validPermGridAssign, gridBotInc, hjne0, hj1.2]
  have hleft : validPermGridAssign π (gridLeftInc i j hjpos).1 =
      if (π ⟨i.1 - 1, by omega⟩).1 + 1 ≤ j.1 - 1 then 1 else 0 := by
    simp [validPermGridAssign, gridLeftInc, hine0, hi1.2]
  have hright : validPermGridAssign π (gridRightInc i j hjN).1 =
      if (π ⟨i.1 - 1, by omega⟩).1 + 1 ≤ j.1 then 1 else 0 := by
    simp [validPermGridAssign, gridRightInc, hine0, hi1.2]
  unfold permGridSub
  simp only [hipos, hiN, hjpos, hjN, ↓reduceDIte, htop, hbot, hleft, hright]
  rw [permGridSubVal_interior F hi1 hj1]
  let i0 : Fin n := ⟨i.1 - 1, by omega⟩
  let j0 : Fin n := ⟨j.1 - 1, by omega⟩
  by_cases hpi : π i0 = j0
  · have hpis : π.symm j0 = i0 := by rw [← hpi, Equiv.symm_apply_apply]
    have h1 : ¬ (π.symm j0).1 + 1 ≤ i.1 - 1 := by rw [hpis]; dsimp [i0]; omega
    have h2 : (π.symm j0).1 + 1 ≤ i.1 := by rw [hpis]; dsimp [i0]; omega
    have h3 : ¬ (π i0).1 + 1 ≤ j.1 - 1 := by rw [hpi]; dsimp [j0]; omega
    have h4 : (π i0).1 + 1 ≤ j.1 := by rw [hpi]; dsimp [j0]; omega
    have hne : ¬ ((0 : Fin 2) = 1 ∧ (0 : Fin 2) = 1) := by decide
    simp only [i0, j0] at hpi h1 h2 h3 h4
    simp only [h1, h2, h3, h4, ↓reduceIte, hne, and_self]
    simp only [hpi, ↓reduceIte]
  · have hpis : π.symm j0 ≠ i0 := fun h => hpi (by rw [← h, Equiv.apply_symm_apply])
    have hpi_v : (π i0).1 ≠ j0.1 := fun h => hpi (Fin.ext h)
    have hpis_v : (π.symm j0).1 ≠ i0.1 := fun h => hpis (Fin.ext h)
    have htb : (if (π.symm j0).1 + 1 ≤ i.1 - 1 then (1 : Fin 2) else 0) =
        (if (π.symm j0).1 + 1 ≤ i.1 then 1 else 0) := by
      split_ifs <;> first | rfl | (exfalso; dsimp [i0] at hpis_v; omega)
    have hlr : (if (π i0).1 + 1 ≤ j.1 - 1 then (1 : Fin 2) else 0) =
        (if (π i0).1 + 1 ≤ j.1 then 1 else 0) := by
      split_ifs <;> first | rfl | (exfalso; dsimp [j0] at hpi_v; omega)
    simp only [i0, j0] at hpi htb hlr
    simp only [hpi, ↓reduceIte, htb, hlr, and_self]

private theorem validPermGridAssign_eval_border (F : Type*) [CommSemiring F] {n : ℕ}
    (π : Equiv.Perm (Fin n)) (i j : Fin (n + 2))
    (hbdr : ¬ ((1 ≤ i.1 ∧ i.1 ≤ n) ∧ (1 ≤ j.1 ∧ j.1 ≤ n))) :
    permGridSub F n ⟨(i, j), fun e => validPermGridAssign π e.1⟩ = Sum.inl (1 : F) := by
  unfold permGridSub
  by_cases hi1 : 1 ≤ i.1 ∧ i.1 ≤ n
  · have hnotj : ¬ (1 ≤ j.1 ∧ j.1 ≤ n) := fun hj => hbdr ⟨hi1, hj⟩
    have hipos : 0 < i.1 := by omega
    have hiN : i.1 + 1 < n + 2 := by omega
    have hine0 : ¬ i.1 = 0 := by omega
    by_cases hj0 : j.1 = 0
    · have hjN : j.1 + 1 < n + 2 := by omega
      have hnotjpos : ¬ 0 < j.1 := by omega
      have ht : validPermGridAssign π (gridTopInc i j hipos).1 = 0 := by
        simp [validPermGridAssign, gridTopInc, hj0]
      have hb : validPermGridAssign π (gridBotInc i j hiN).1 = 0 := by
        simp [validPermGridAssign, gridBotInc, hj0]
      have hr : validPermGridAssign π (gridRightInc i j hjN).1 = 0 := by
        have hnotle : ¬ (π ⟨i.1 - 1, by omega⟩).1 + 1 ≤ j.1 := by omega
        simp [validPermGridAssign, gridRightInc, hine0, hi1.2, hnotle]
      simp only [hipos, hiN, hjN, hnotjpos, ↓reduceDIte, ht, hb, hr]
      rw [hj0, permGridSubVal_left F hi1]; simp
    · have hjEq : j.1 = n + 1 := by omega
      have hjpos : 0 < j.1 := by omega
      have hnotjN : ¬ j.1 + 1 < n + 2 := by omega
      have hnotjle : ¬ j.1 ≤ n := by omega
      have ht : validPermGridAssign π (gridTopInc i j hipos).1 = 1 := by
        simp [validPermGridAssign, gridTopInc, hj0, hnotjle]
      have hb : validPermGridAssign π (gridBotInc i j hiN).1 = 1 := by
        simp [validPermGridAssign, gridBotInc, hj0, hnotjle]
      have hl : validPermGridAssign π (gridLeftInc i j hjpos).1 = 1 := by
        have hle : (π ⟨i.1 - 1, by omega⟩).1 + 1 ≤ j.1 - 1 := by
          have := (π ⟨i.1 - 1, by omega⟩).2; omega
        simp [validPermGridAssign, gridLeftInc, hine0, hi1.2, hle]
      simp only [hipos, hiN, hjpos, hnotjN, ↓reduceDIte, ht, hb, hl]
      rw [hjEq, permGridSubVal_right F hi1]; simp
  · by_cases hi0 : i.1 = 0
    · have hiN : i.1 + 1 < n + 2 := by omega
      have hnotipos : ¬ 0 < i.1 := by omega
      by_cases hj0 : j.1 = 0
      · have hjN : j.1 + 1 < n + 2 := by omega
        have hnotjpos : ¬ 0 < j.1 := by omega
        have hr : validPermGridAssign π (gridRightInc i j hjN).1 = 0 := by
          simp [validPermGridAssign, gridRightInc, hi0]
        have hb : validPermGridAssign π (gridBotInc i j hiN).1 = 0 := by
          simp [validPermGridAssign, gridBotInc, hj0]
        simp only [hiN, hnotipos, hjN, hnotjpos, ↓reduceDIte, hr, hb]
        rw [hi0, hj0, permGridSubVal_tl]; simp
      · by_cases hjle : j.1 ≤ n
        · have hj1 : 1 ≤ j.1 ∧ j.1 ≤ n := ⟨by omega, hjle⟩
          have hjpos : 0 < j.1 := by omega
          have hjN : j.1 + 1 < n + 2 := by omega
          have hl : validPermGridAssign π (gridLeftInc i j hjpos).1 = 0 := by
            simp [validPermGridAssign, gridLeftInc, hi0]
          have hr : validPermGridAssign π (gridRightInc i j hjN).1 = 0 := by
            simp [validPermGridAssign, gridRightInc, hi0]
          have hb : validPermGridAssign π (gridBotInc i j hiN).1 = 0 := by
            have hnotle : ¬ (π.symm ⟨j.1 - 1, by omega⟩).1 + 1 ≤ i.1 := by omega
            simp [validPermGridAssign, gridBotInc, hj0, hjle, hnotle]
          simp only [hiN, hnotipos, hjpos, hjN, ↓reduceDIte, hl, hr, hb]
          rw [hi0, permGridSubVal_top F hj1]; simp
        · have hjEq : j.1 = n + 1 := by omega
          have hjpos : 0 < j.1 := by omega
          have hnotjN : ¬ j.1 + 1 < n + 2 := by omega
          have hl : validPermGridAssign π (gridLeftInc i j hjpos).1 = 0 := by
            simp [validPermGridAssign, gridLeftInc, hi0]
          have hb : validPermGridAssign π (gridBotInc i j hiN).1 = 1 := by
            simp [validPermGridAssign, gridBotInc, hj0, hjle]
          simp only [hiN, hnotipos, hjpos, hnotjN, ↓reduceDIte, hl, hb]
          rw [hi0, hjEq, permGridSubVal_tr]; simp
    · have hiEq : i.1 = n + 1 := by omega
      have hipos : 0 < i.1 := by omega
      have hnotiN : ¬ i.1 + 1 < n + 2 := by omega
      have hnotile : ¬ i.1 ≤ n := by omega
      by_cases hj0 : j.1 = 0
      · have hjN : j.1 + 1 < n + 2 := by omega
        have hnotjpos : ¬ 0 < j.1 := by omega
        have hr : validPermGridAssign π (gridRightInc i j hjN).1 = 1 := by
          simp [validPermGridAssign, gridRightInc, hi0, hnotile]
        have ht : validPermGridAssign π (gridTopInc i j hipos).1 = 0 := by
          simp [validPermGridAssign, gridTopInc, hj0]
        simp only [hipos, hnotiN, hjN, hnotjpos, ↓reduceDIte, hr, ht]
        rw [hiEq, hj0, permGridSubVal_bl]; simp
      · by_cases hjle : j.1 ≤ n
        · have hj1 : 1 ≤ j.1 ∧ j.1 ≤ n := ⟨by omega, hjle⟩
          have hjpos : 0 < j.1 := by omega
          have hjN : j.1 + 1 < n + 2 := by omega
          have hl : validPermGridAssign π (gridLeftInc i j hjpos).1 = 1 := by
            simp [validPermGridAssign, gridLeftInc, hi0, hnotile]
          have hr : validPermGridAssign π (gridRightInc i j hjN).1 = 1 := by
            simp [validPermGridAssign, gridRightInc, hi0, hnotile]
          have ht : validPermGridAssign π (gridTopInc i j hipos).1 = 1 := by
            have hle : (π.symm ⟨j.1 - 1, by omega⟩).1 + 1 ≤ i.1 - 1 := by
              have := (π.symm ⟨j.1 - 1, by omega⟩).2; omega
            simp [validPermGridAssign, gridTopInc, hj0, hjle, hle]
          simp only [hipos, hnotiN, hjpos, hjN, ↓reduceDIte, hl, hr, ht]
          rw [hiEq, permGridSubVal_bot F hj1]; simp
        · have hjEq : j.1 = n + 1 := by omega
          have hjpos : 0 < j.1 := by omega
          have hnotjN : ¬ j.1 + 1 < n + 2 := by omega
          have hl : validPermGridAssign π (gridLeftInc i j hjpos).1 = 1 := by
            simp [validPermGridAssign, gridLeftInc, hi0, hnotile]
          have ht : validPermGridAssign π (gridTopInc i j hipos).1 = 1 := by
            simp [validPermGridAssign, gridTopInc, hj0, hjle]
          simp only [hipos, hnotiN, hjpos, hnotjN, ↓reduceDIte, hl, ht]
          rw [hiEq, hjEq, permGridSubVal_br]; simp

/-- Explicit polynomial evaluation of `permGridSub` on the Boolean grid graph tensor yields
`permTensor F n`. -/
theorem permGridSub_eval (F : Type*) [CommSemiring F] (n : ℕ) :
    applySimpleSub (permGridSub F n)
      (Tensor.toMvPolynomial (graphTensor F (gridGraph (n + 2) (n + 2)) 2)) =
    Tensor.toMvPolynomial (permTensor F n) := by
  classical
  let σ := permGridSub F n
  change applySimpleSub σ _ = _
  rw [toMvPolynomial_permTensor, toMvPolynomial_graphTensor, applySimpleSub_eq_eval₂,
    MvPolynomial.eval₂_sum]
  let good : Finset (GridEdge (n + 2) (n + 2) → Fin 2) :=
    Finset.univ.image (validPermGridAssign (n := n))
  have hinj : Function.Injective (validPermGridAssign (n := n)) := by
    intro π₁ π₂ h
    ext i
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have he := congrFun h (.horiz ⟨i.1 + 1, by omega⟩ ⟨(π₁ i).1 + 1, by omega⟩)
      simp only [validPermGridAssign] at he
      have h1 : ¬ (i.1 + 1 = 0) := by omega
      have h2 : i.1 + 1 ≤ n := by omega
      have hi : (⟨i.1 + 1 - 1, by omega⟩ : Fin n) = i := Fin.ext (by simp)
      simp only [h1, ↓reduceDIte, h2, hi] at he
      have hle1 : (π₁ i).1 + 1 ≤ (π₁ i).1 + 1 := le_rfl
      have hle2 : ¬ (π₂ i).1 + 1 ≤ (π₁ i).1 + 1 := by omega
      simp only [hle1, hle2, ↓reduceIte] at he
      exact absurd he (by decide)
    · have he := congrFun h (.horiz ⟨i.1 + 1, by omega⟩ ⟨(π₂ i).1 + 1, by omega⟩)
      simp only [validPermGridAssign] at he
      have h1 : ¬ (i.1 + 1 = 0) := by omega
      have h2 : i.1 + 1 ≤ n := by omega
      have hi : (⟨i.1 + 1 - 1, by omega⟩ : Fin n) = i := Fin.ext (by simp)
      simp only [h1, ↓reduceDIte, h2, hi] at he
      have hle1 : ¬ (π₁ i).1 + 1 ≤ (π₂ i).1 + 1 := by omega
      have hle2 : (π₂ i).1 + 1 ≤ (π₂ i).1 + 1 := le_rfl
      simp only [hle1, hle2, ↓reduceIte] at he
      exact absurd he (by decide)
  let evalV (f : GridEdge (n + 2) (n + 2) → Fin 2) (x : Fin (n + 2) × Fin (n + 2)) :
      MvPolynomial (Σ _ : Fin n, Fin n) F :=
    Sum.elim MvPolynomial.C MvPolynomial.X (σ ⟨x, fun e => f e.1⟩)
  have heval_prod : ∀ f : GridEdge (n + 2) (n + 2) → Fin 2,
      MvPolynomial.eval₂ MvPolynomial.C (fun v => Sum.elim MvPolynomial.C MvPolynomial.X (σ v))
        (∏ x : Fin (n + 2) × Fin (n + 2), MvPolynomial.X ⟨x, fun e => f e.1⟩) =
      ∏ x : Fin (n + 2) × Fin (n + 2), evalV f x := fun f => by
    rw [MvPolynomial.eval₂_prod]
    refine Finset.prod_congr rfl fun x _ => by rw [MvPolynomial.eval₂_X]
  simp_rw [heval_prod]
  rw [← Finset.sum_subset (Finset.subset_univ good)]
  · rw [Finset.sum_image (fun π₁ _ π₂ _ h => hinj h)]
    refine Finset.sum_congr rfl fun π _ => ?_
    let f := validPermGridAssign π
    let flipSet : Finset (Fin (n + 2) × Fin (n + 2)) :=
      Finset.univ.image fun i0 : Fin n => (⟨i0.1 + 1, by omega⟩, ⟨(π i0).1 + 1, by omega⟩)
    rw [← Finset.prod_subset (Finset.subset_univ flipSet)]
    · rw [Finset.prod_image]
      · refine Finset.prod_congr rfl fun i0 _ => ?_
        dsimp only [evalV, σ, f]
        have hi1 : 1 ≤ i0.1 + 1 ∧ i0.1 + 1 ≤ n := ⟨by omega, by omega⟩
        have hj1 : 1 ≤ (π i0).1 + 1 ∧ (π i0).1 + 1 ≤ n := ⟨by omega, by omega⟩
        rw [validPermGridAssign_eval_interior F π _ _ hi1 hj1]
        have hiEq : (⟨i0.1 + 1 - 1, by omega⟩ : Fin n) = i0 := Fin.ext (by simp)
        have hjEq : (⟨(π i0).1 + 1 - 1, by omega⟩ : Fin n) = π i0 := Fin.ext (by simp)
        simp only [hiEq, hjEq, ↓reduceIte, Sum.elim_inr]
      · intro a _ b _ h
        have h1 := congrArg (fun p : Fin (n + 2) × Fin (n + 2) => p.1.1) h
        dsimp at h1; exact Fin.ext (by omega)
    · intro ⟨i, j⟩ _ hnot
      dsimp only [evalV, σ, f]
      by_cases hint : (1 ≤ i.1 ∧ i.1 ≤ n) ∧ (1 ≤ j.1 ∧ j.1 ≤ n)
      · rw [validPermGridAssign_eval_interior F π i j hint.1 hint.2]
        have hne : π ⟨i.1 - 1, by omega⟩ ≠ ⟨j.1 - 1, by omega⟩ := by
          intro hpi; apply hnot
          refine Finset.mem_image.mpr ⟨⟨i.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          refine Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext ?_)
          change (π ⟨i.1 - 1, by omega⟩).1 + 1 = j.1
          rw [hpi]; dsimp; omega
        simp only [hne, ↓reduceIte, Sum.elim_inl, map_one]
      · rw [validPermGridAssign_eval_border F π i j hint]
        simp only [Sum.elim_inl, map_one]
  · intro f _ hf
    by_contra hne0
    have hnz : ∀ (i j : Fin (n + 2)),
        permGridSubVal F n i.1 j.1
          (if hi : 0 < i.1 then f (gridTopInc i j hi).1 else 0)
          (if hi : i.1 + 1 < n + 2 then f (gridBotInc i j hi).1 else 1)
          (if hj : 0 < j.1 then f (gridLeftInc i j hj).1 else 0)
          (if hj : j.1 + 1 < n + 2 then f (gridRightInc i j hj).1 else 1) ≠ Sum.inl (0 : F) := by
      intro i j hx
      apply hne0
      refine Finset.prod_eq_zero (Finset.mem_univ (i, j)) ?_
      dsimp only [evalV, σ, permGridSub]
      rw [hx]; simp
    have hif : ∀ {P : Prop} [Decidable P],
        (if P then Sum.inl (1 : F) else (Sum.inl (0 : F) : F ⊕ (Σ _ : Fin n, Fin n))) ≠
          Sum.inl (0 : F) → P := by
      intro P _ hP
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hP
      exact hP rfl
    have htop_row : ∀ j : Fin (n + 1), f (.horiz ⟨0, by omega⟩ j) = 0 := by
      intro j
      by_cases hj0 : j.1 = 0
      · have h := hnz ⟨0, by omega⟩ ⟨0, by omega⟩
        rw [permGridSubVal_tl] at h
        have hr := (hif h).1
        have h0lt : 0 + 1 < n + 2 := by omega
        simp only [h0lt, ↓reduceDIte, gridRightInc] at hr
        have hjEq : (⟨0, by omega⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp; omega)
        rwa [← hjEq]
      · have hj1 : 1 ≤ j.1 ∧ j.1 ≤ n := ⟨by omega, by omega⟩
        have h := hnz ⟨0, by omega⟩ ⟨j.1, by omega⟩
        rw [permGridSubVal_top F hj1] at h
        have hr := (hif h).2.1
        have hjN : j.1 + 1 < n + 2 := by omega
        simp only [hjN, ↓reduceDIte, gridRightInc] at hr
        exact hr
    have hbot_row : ∀ j : Fin (n + 1), f (.horiz ⟨n + 1, by omega⟩ j) = 1 := by
      intro j
      by_cases hj0 : j.1 = 0
      · have h := hnz ⟨n + 1, by omega⟩ ⟨0, by omega⟩
        rw [permGridSubVal_bl] at h
        have hr := (hif h).1
        have h0lt : 0 + 1 < n + 2 := by omega
        simp only [h0lt, ↓reduceDIte, gridRightInc] at hr
        have hjEq : (⟨0, by omega⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp; omega)
        rwa [← hjEq]
      · have hj1 : 1 ≤ j.1 ∧ j.1 ≤ n := ⟨by omega, by omega⟩
        have h := hnz ⟨n + 1, by omega⟩ ⟨j.1, by omega⟩
        rw [permGridSubVal_bot F hj1] at h
        have hr := (hif h).2.1
        have hjN : j.1 + 1 < n + 2 := by omega
        simp only [hjN, ↓reduceDIte, gridRightInc] at hr
        exact hr
    have hleft_col : ∀ i : Fin (n + 1), f (.vert i ⟨0, by omega⟩) = 0 := by
      intro i
      by_cases hi0 : i.1 = 0
      · have h := hnz ⟨0, by omega⟩ ⟨0, by omega⟩
        rw [permGridSubVal_tl] at h
        have hb := (hif h).2
        have h0lt : 0 + 1 < n + 2 := by omega
        simp only [h0lt, ↓reduceDIte, gridBotInc] at hb
        have hiEq : (⟨0, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
        rwa [← hiEq]
      · have hi1 : 1 ≤ i.1 ∧ i.1 ≤ n := ⟨by omega, by omega⟩
        have h := hnz ⟨i.1, by omega⟩ ⟨0, by omega⟩
        rw [permGridSubVal_left F hi1] at h
        have hb := (hif h).2.1
        have hiN : i.1 + 1 < n + 2 := by omega
        simp only [hiN, ↓reduceDIte, gridBotInc] at hb
        exact hb
    have hright_col : ∀ i : Fin (n + 1), f (.vert i ⟨n + 1, by omega⟩) = 1 := by
      intro i
      by_cases hi0 : i.1 = 0
      · have h := hnz ⟨0, by omega⟩ ⟨n + 1, by omega⟩
        rw [permGridSubVal_tr] at h
        have hb := (hif h).2
        have h0lt : 0 + 1 < n + 2 := by omega
        simp only [h0lt, ↓reduceDIte, gridBotInc] at hb
        have hiEq : (⟨0, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
        rwa [← hiEq]
      · have hi1 : 1 ≤ i.1 ∧ i.1 ≤ n := ⟨by omega, by omega⟩
        have h := hnz ⟨i.1, by omega⟩ ⟨n + 1, by omega⟩
        rw [permGridSubVal_right F hi1] at h
        have hb := (hif h).2.1
        have hiN : i.1 + 1 < n + 2 := by omega
        simp only [hiN, ↓reduceDIte, gridBotInc] at hb
        exact hb
    have hrow_start : ∀ i : Fin n, f (.horiz ⟨i.1 + 1, by omega⟩ ⟨0, by omega⟩) = 0 := by
      intro i
      have hi1 : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ n := ⟨by omega, by omega⟩
      have h := hnz ⟨i.1 + 1, by omega⟩ ⟨0, by omega⟩
      rw [permGridSubVal_left F hi1] at h
      have hr := (hif h).2.2
      have h0lt : 0 + 1 < n + 2 := by omega
      simp only [h0lt, ↓reduceDIte, gridRightInc] at hr
      exact hr
    have hrow_end : ∀ i : Fin n, f (.horiz ⟨i.1 + 1, by omega⟩ ⟨n, by omega⟩) = 1 := by
      intro i
      have hi1 : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ n := ⟨by omega, by omega⟩
      have h := hnz ⟨i.1 + 1, by omega⟩ ⟨n + 1, by omega⟩
      rw [permGridSubVal_right F hi1] at h
      have hl := (hif h).2.2
      have hjpos : 0 < n + 1 := by omega
      simp only [hjpos, ↓reduceDIte, gridLeftInc, Nat.add_sub_cancel] at hl
      exact hl
    have hcol_start : ∀ j : Fin n, f (.vert ⟨0, by omega⟩ ⟨j.1 + 1, by omega⟩) = 0 := by
      intro j
      have hj1 : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ n := ⟨by omega, by omega⟩
      have h := hnz ⟨0, by omega⟩ ⟨j.1 + 1, by omega⟩
      rw [permGridSubVal_top F hj1] at h
      have hb := (hif h).2.2
      have h0lt : 0 + 1 < n + 2 := by omega
      simp only [h0lt, ↓reduceDIte, gridBotInc] at hb
      exact hb
    have hcol_end : ∀ j : Fin n, f (.vert ⟨n, by omega⟩ ⟨j.1 + 1, by omega⟩) = 1 := by
      intro j
      have hj1 : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ n := ⟨by omega, by omega⟩
      have h := hnz ⟨n + 1, by omega⟩ ⟨j.1 + 1, by omega⟩
      rw [permGridSubVal_bot F hj1] at h
      have ht := (hif h).2.2
      have hipos : 0 < n + 1 := by omega
      simp only [hipos, ↓reduceDIte, gridTopInc, Nat.add_sub_cancel] at ht
      exact ht
    have hint : ∀ (i j : Fin n),
        (f (.vert ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩) =
          f (.vert ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩) ∧
         f (.horiz ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩) =
          f (.horiz ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩)) ∨
        (f (.vert ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩) = 0 ∧
         f (.horiz ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩) = 0 ∧
         f (.horiz ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩) = 1 ∧
         f (.vert ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩) = 1) := by
      intro i j
      have hi1 : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ n := ⟨by omega, by omega⟩
      have hj1 : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ n := ⟨by omega, by omega⟩
      have h := hnz ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩
      rw [permGridSubVal_interior F hi1 hj1] at h
      have hipos : 0 < i.1 + 1 := by omega
      have hiN : i.1 + 1 + 1 < n + 2 := by omega
      have hjpos : 0 < j.1 + 1 := by omega
      have hjN : j.1 + 1 + 1 < n + 2 := by omega
      simp only [hipos, hiN, hjpos, hjN, ↓reduceDIte, gridTopInc, gridBotInc, gridLeftInc,
        gridRightInc, Nat.add_sub_cancel] at h
      by_cases hc1 : f (.vert ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩) =
          f (.vert ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩) ∧
        f (.horiz ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩) =
          f (.horiz ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩)
      · exact Or.inl hc1
      · refine Or.inr ?_
        by_contra hc2
        simp only [hc1, hc2, ↓reduceIte] at h
        exact h rfl
    have hrow_mono : ∀ (i j : Fin n),
        f (.horiz ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩) ≤
          f (.horiz ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩) := by
      intro i j
      rcases hint i j with ⟨_, hlr⟩ | ⟨_, hl, hr, _⟩
      · rw [hlr]
      · rw [hl, hr]; decide
    have hcol_mono : ∀ (i j : Fin n),
        f (.vert ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩) ≤
          f (.vert ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩) := by
      intro i j
      rcases hint i j with ⟨htb, _⟩ | ⟨ht, _, _, hb⟩
      · rw [htb]
      · rw [ht, hb]; decide
    have hr_ex : ∀ i : Fin n, ∃! j : Fin n,
        f (.horiz ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩) = 0 ∧
        f (.horiz ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩) = 1 :=
      fun i => monotone_fin2_unique_step
        (fun k => f (.horiz ⟨i.1 + 1, by omega⟩ k)) (hrow_start i) (hrow_end i) (hrow_mono i)
    have hc_ex : ∀ j : Fin n, ∃! i : Fin n,
        f (.vert ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩) = 0 ∧
        f (.vert ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩) = 1 :=
      fun j => monotone_fin2_unique_step
        (fun k => f (.vert k ⟨j.1 + 1, by omega⟩)) (hcol_start j) (hcol_end j)
        (fun i => hcol_mono i j)
    choose rFlip hrAll using hr_ex
    choose cFlip hcAll using hc_ex
    let π : Equiv.Perm (Fin n) :=
      { toFun := rFlip
        invFun := cFlip
        left_inv := fun i => by
          refine ((hcAll (rFlip i)).2 i ?_).symm
          rcases hint i (rFlip i) with ⟨_, hlr⟩ | ⟨ht, _, _, hb⟩
          · exfalso; rw [(hrAll i).1.1, (hrAll i).1.2] at hlr; exact absurd hlr (by decide)
          · exact ⟨ht, hb⟩
        right_inv := fun j => by
          refine ((hrAll (cFlip j)).2 j ?_).symm
          rcases hint (cFlip j) j with ⟨htb, _⟩ | ⟨_, hl, hr, _⟩
          · exfalso; rw [(hcAll j).1.1, (hcAll j).1.2] at htb; exact absurd htb (by decide)
          · exact ⟨hl, hr⟩ }
    apply hf
    refine Finset.mem_image.mpr ⟨π, Finset.mem_univ π, ?_⟩
    funext e
    cases e with
    | horiz i j =>
      dsimp only [validPermGridAssign]
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceDIte]
        have hiEq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hiEq, htop_row j]
      · by_cases hile : i.1 ≤ n
        · simp only [hi0, hile, ↓reduceDIte]
          let i0 : Fin n := ⟨i.1 - 1, by omega⟩
          have hiEq : (⟨i0.1 + 1, by omega⟩ : Fin (n + 2)) = i := Fin.ext (by dsimp [i0]; omega)
          have hform := monotone_fin2_formula (fun k => f (.horiz ⟨i0.1 + 1, by omega⟩ k))
            (hrow_mono i0) (hrAll i0).1.1 (hrAll i0).1.2 j
          rw [hiEq] at hform
          exact hform.symm
        · simp only [hi0, hile, ↓reduceDIte]
          have hiEq : i = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hiEq, hbot_row j]
    | vert i j =>
      dsimp only [validPermGridAssign]
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceDIte]
        have hjEq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hjEq, hleft_col i]
      · by_cases hjle : j.1 ≤ n
        · simp only [hj0, hjle, ↓reduceDIte]
          let j0 : Fin n := ⟨j.1 - 1, by omega⟩
          have hjEq : (⟨j0.1 + 1, by omega⟩ : Fin (n + 2)) = j := Fin.ext (by dsimp [j0]; omega)
          have hform := monotone_fin2_formula (fun k => f (.vert k ⟨j0.1 + 1, by omega⟩))
            (fun r => hcol_mono r j0) (hcAll j0).1.1 (hcAll j0).1.2 i
          rw [hjEq] at hform
          exact hform.symm
        · simp only [hj0, hjle, ↓reduceDIte]
          have hjEq : j = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hjEq, hright_col i]

/-- Lemma 4.4 (`lem:per-from-grid`, `main.tex:1068-1166`): the `n × n` permanent tensor `per_n` is
a projection of the Boolean grid graph tensor `T_{G_{n+2, n+2}, 2}`. -/
theorem lem_per_from_grid (F : Type*) [CommSemiring F] (n : ℕ) :
    IsProjection (permTensor F n) (graphTensor F (gridGraph (n + 2) (n + 2)) 2) :=
  ⟨permGridSub F n,
    fun ⟨_, _⟩ _ _ _ _ _ _ h₁ h₂ =>
      Fin.ext ((permGridSubVal_inr_fst h₁).trans (permGridSubVal_inr_fst h₂).symm),
    permGridSub_eval F n⟩

/-- Grid-based corollary (`main.tex:1169-1172`): exact submultiplicativity cannot hold for all
tensor orders `d : ℕ` over any field `F` of characteristic `≠ 2` (via `cor_submult_grid` and
`lem_per_from_grid`). -/
theorem thm_not_forall_submult_via_grid (F : Type*) [Field F] (hchar : ringChar F ≠ 2) :
    ¬ (∀ d : ℕ, IsSubmultOn F d) := by
  intro hAll
  have hVP : Cslib.Circuits.Arithmetic.permFamily F ∈ Cslib.Circuits.Arithmetic.VP F := by
    rw [Cslib.Circuits.Arithmetic.mem_VP_iff]
    refine ⟨Cslib.Circuits.Arithmetic.isPFamily_permFamily,
      fun n => 5 * circuitComplexity (permTensor F n) + 2, ?_,
      fun n => computedWithin_permFamily_of_circuitComplexity F n⟩
    rw [Cslib.polynomiallyBounded_iff_le]
    refine ⟨5 * 256 * 2 ^ 8 + 2, 8, fun n => ?_⟩
    have hproj := circuitComplexity_le_of_isProjection (lem_per_from_grid F n)
    have hsmul : IsEquiv (graphTensor F ((gridGraph (n + 2) (n + 2)).smul 1) 2)
        (graphTensor F (gridGraph (n + 2) (n + 2)) 2) := by
      simpa using rem_sum_rule F (gridGraph (n + 2) (n + 2)) 1 2
    rw [← circuitComplexity_eq_of_isEquiv hsmul] at hproj
    have hgrid := cor_submult_grid F (n + 2) (n + 2) 1 2 (by omega)
      (hAll ((n + 2) * (n + 2)))
    have hle : circuitComplexity (permTensor F n) ≤ 256 * (n + 2) ^ 8 := by
      calc circuitComplexity (permTensor F n)
          ≤ 16 * (n + 2) ^ 4 * (n + 2) ^ 4 * 2 ^ (4 * 1) := hproj.trans hgrid
        _ = 256 * (n + 2) ^ 8 := by ring
    have hpow : (n + 2) ^ 8 ≤ 2 ^ 8 * (n + 1) ^ 8 := by
      calc (n + 2) ^ 8 ≤ (2 * (n + 1)) ^ 8 := Nat.pow_le_pow_left (by omega) 8
        _ = 2 ^ 8 * (n + 1) ^ 8 := mul_pow _ _ _
    have hone : 1 ≤ (n + 1) ^ 8 := one_le_pow₀ (by omega)
    nlinarith
  obtain ⟨p, _⟩ := CharP.exists F
  have hp_ne2 : p ≠ 2 := by rw [← ringChar.eq F p]; exact hchar
  obtain ⟨m₀, hm₀⟩ := Cslib.Circuits.Arithmetic.size_gt_of_charP p
    (CharP.char_is_prime_or_zero F p).symm
  exact Cslib.Circuits.Arithmetic.PolynomialFamily.not_mem_VP_of_rpow_lt
    (fun m hm s hs => (hm₀ F m hm s).2 hp_ne2 hs) hVP

end Papers.arxiv_2602_11975
