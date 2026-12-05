module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Canel, "A Metric Extension Theorem",
   arXiv:2610.00344, https://arxiv.org/abs/2610.00344. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00344.ChainModulus

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.TietzeExtension

/-!
# Shortest-Path Metric Extension on Closed Equivalence Relations

This module completes the proof of the main metric extension theorem of Jacob Canel's preprint
*A Metric Extension Theorem* (`arXiv:2610.00344`) using the concave chain-modulus from
`Papers.arxiv_2610_00344.ChainModulus`. Given a compact metrizable space `X`, a closed
equivalence relation `R ⊆ X × X`, a continuous family of fiberwise metrics `d : R → ℝ`, a
symmetrized continuous Tietze extension `dHat : C(X × X, ℝ)`, a compatible quotient metric `r₀` on
`X / R`, and the resulting chain-modulus `φ`, we define the shortest-path distance `chainPathDist`
associated with the edge weights `d(x, y)` on `R` and `max (dHat(x, y)) 0 + φ(r₀([x], [y]))` off
`R`, prove it is a continuous metric on `X` extending `d`, and obtain a `CompatibleMetric X` and
`MetricSpace X`.

## Main declarations

- `Papers.arxiv_2610_00344.metric_extension_of_isClosed_equivalence`: every continuous family of
  fiberwise metrics `d : R → ℝ` on a closed equivalence relation `R ⊆ X × X` over a compact
  metrizable space `X` extends to a `TopologicalSpace.CompatibleMetric X`.
- `Papers.arxiv_2610_00344.exists_metricSpace_extension_of_isClosed_equivalence`: `MetricSpace`
  formulation of the main extension theorem preserving the ambient topology of `X`.

## Source correspondence

- Preprint: `main.tex` (`arXiv:2610.00344`).
- `\label{thm:maintheorem}` (Section 2, lines 174–176 & repaired proof replacing lines
  231–254): `Papers.arxiv_2610_00344.metric_extension_of_isClosed_equivalence`,
  `Papers.arxiv_2610_00344.exists_metricSpace_extension_of_isClosed_equivalence`.

## Formalization Notes

- As documented in `README.md#formalization-notes` and formalized in
  `Papers.arxiv_2610_00344.Counterexamples`, the single-bridge step in the Zorn's-lemma
  proof of `\label{thm:maintheorem}` (`main.tex`, lines 250–251) does not preserve the
  four-point condition defining the poset `A`. This module proves `\label{thm:maintheorem}`
  unconditionally via `exists_chain_modulus` and the shortest-path metric `chainPathDist`.
-/

@[expose] public section

open Filter Function Set Topology PaperLib

namespace Papers.arxiv_2610_00344

section PathMetricExtension

private noncomputable def chainEdgeWeight {X : Type*} [TopologicalSpace X]
    {R : Set (X × X)} (hRe : Equivalence (fun x y ↦ (x, y) ∈ R)) (d : R → ℝ)
    (dHat : C(X × X, ℝ))
    (r₀ : TopologicalSpace.CompatibleMetric (Quotient (setoidOfRel R hRe)))
    (φ : ℝ → ℝ) (x y : X) : ℝ :=
  @dite ℝ ((x, y) ∈ R) (Classical.propDecidable _)
    (fun h ↦ d ⟨(x, y), h⟩)
    (fun _ ↦ max (dHat (x, y)) 0 + φ (r₀ ⟦x⟧ ⟦y⟧))

private lemma chainEdgeWeight_of_mem {X : Type*} [TopologicalSpace X]
    {R : Set (X × X)} {hRe : Equivalence (fun x y ↦ (x, y) ∈ R)} {d : R → ℝ}
    {dHat : C(X × X, ℝ)}
    {r₀ : TopologicalSpace.CompatibleMetric (Quotient (setoidOfRel R hRe))}
    {φ : ℝ → ℝ} {x y : X} (hxy : (x, y) ∈ R) :
    chainEdgeWeight hRe d dHat r₀ φ x y = d ⟨(x, y), hxy⟩ := by
  simp [chainEdgeWeight, hxy]

private lemma chainEdgeWeight_of_not_mem {X : Type*} [TopologicalSpace X]
    {R : Set (X × X)} {hRe : Equivalence (fun x y ↦ (x, y) ∈ R)} {d : R → ℝ}
    {dHat : C(X × X, ℝ)}
    {r₀ : TopologicalSpace.CompatibleMetric (Quotient (setoidOfRel R hRe))}
    {φ : ℝ → ℝ} {x y : X} (hxy : (x, y) ∉ R) :
    chainEdgeWeight hRe d dHat r₀ φ x y = max (dHat (x, y)) 0 + φ (r₀ ⟦x⟧ ⟦y⟧) := by
  simp [chainEdgeWeight, hxy]

private lemma chainEdgeWeight_nonneg {X : Type*} [TopologicalSpace X]
    {R : Set (X × X)} {hRe : Equivalence (fun x y ↦ (x, y) ∈ R)} {d : R → ℝ}
    (hd : IsContinuousFiberwiseMetric hRe d) (dHat : C(X × X, ℝ))
    (r₀ : TopologicalSpace.CompatibleMetric (Quotient (setoidOfRel R hRe)))
    {φ : ℝ → ℝ} (hφ_nn : ∀ t : ℝ, 0 ≤ φ t) (x y : X) :
    0 ≤ chainEdgeWeight hRe d dHat r₀ φ x y := by
  by_cases hxy : (x, y) ∈ R
  · rw [chainEdgeWeight_of_mem hxy]
    exact hd.dist_nonneg hxy
  · rw [chainEdgeWeight_of_not_mem hxy]
    exact add_nonneg (le_max_right _ 0) (hφ_nn _)

private lemma chainEdgeWeight_self {X : Type*} [TopologicalSpace X]
    {R : Set (X × X)} {hRe : Equivalence (fun x y ↦ (x, y) ∈ R)} {d : R → ℝ}
    (hd : IsContinuousFiberwiseMetric hRe d) (dHat : C(X × X, ℝ))
    (r₀ : TopologicalSpace.CompatibleMetric (Quotient (setoidOfRel R hRe)))
    (φ : ℝ → ℝ) (x : X) :
    chainEdgeWeight hRe d dHat r₀ φ x x = 0 := by
  rw [chainEdgeWeight_of_mem (hRe.refl x), hd.dist_self x]

private lemma chainEdgeWeight_comm {X : Type*} [TopologicalSpace X]
    {R : Set (X × X)} {hRe : Equivalence (fun x y ↦ (x, y) ∈ R)} {d : R → ℝ}
    (hd : IsContinuousFiberwiseMetric hRe d) {dHat : C(X × X, ℝ)}
    (hdHat_symm : ∀ x y : X, dHat (x, y) = dHat (y, x))
    (r₀ : TopologicalSpace.CompatibleMetric (Quotient (setoidOfRel R hRe)))
    (φ : ℝ → ℝ) (x y : X) :
    chainEdgeWeight hRe d dHat r₀ φ x y = chainEdgeWeight hRe d dHat r₀ φ y x := by
  by_cases hxy : (x, y) ∈ R
  · have hyx : (y, x) ∈ R := hRe.symm hxy
    rw [chainEdgeWeight_of_mem hxy, chainEdgeWeight_of_mem hyx, hd.dist_comm hxy]
  · have hyx : (y, x) ∉ R := fun h ↦ hxy (hRe.symm h)
    rw [chainEdgeWeight_of_not_mem hxy, chainEdgeWeight_of_not_mem hyx,
      hdHat_symm x y, r₀.dist_comm ⟦x⟧ ⟦y⟧]

private lemma chainEdgeWeight_le_upper {X : Type*} [TopologicalSpace X]
    {R : Set (X × X)} {hRe : Equivalence (fun x y ↦ (x, y) ∈ R)} {d : R → ℝ}
    (hd : IsContinuousFiberwiseMetric hRe d) {dHat : C(X × X, ℝ)}
    (hdHat : ∀ (x y : X) (hxy : (x, y) ∈ R), dHat (x, y) = d ⟨(x, y), hxy⟩)
    (r₀ : TopologicalSpace.CompatibleMetric (Quotient (setoidOfRel R hRe)))
    {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (x y : X) :
    chainEdgeWeight hRe d dHat r₀ φ x y ≤ max (dHat (x, y)) 0 + φ (r₀ ⟦x⟧ ⟦y⟧) := by
  by_cases hxy : (x, y) ∈ R
  · rw [chainEdgeWeight_of_mem hxy]
    have hq : (⟦x⟧ : Quotient (setoidOfRel R hRe)) = ⟦y⟧ := Quotient.sound hxy
    rw [hq, r₀.dist_self, hφ0, add_zero, hdHat x y hxy, max_eq_left (hd.dist_nonneg hxy)]
  · rw [chainEdgeWeight_of_not_mem hxy]

private lemma quotient_modulus_le_chainEdgeWeight {X : Type*} [TopologicalSpace X]
    {R : Set (X × X)} {hRe : Equivalence (fun x y ↦ (x, y) ∈ R)} {d : R → ℝ}
    (hd : IsContinuousFiberwiseMetric hRe d) (dHat : C(X × X, ℝ))
    (r₀ : TopologicalSpace.CompatibleMetric (Quotient (setoidOfRel R hRe)))
    {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (x y : X) :
    φ (r₀ ⟦x⟧ ⟦y⟧) ≤ chainEdgeWeight hRe d dHat r₀ φ x y := by
  by_cases hxy : (x, y) ∈ R
  · have hq : (⟦x⟧ : Quotient (setoidOfRel R hRe)) = ⟦y⟧ := Quotient.sound hxy
    rw [chainEdgeWeight_of_mem hxy, hq, r₀.dist_self, hφ0]
    exact hd.dist_nonneg hxy
  · rw [chainEdgeWeight_of_not_mem hxy]
    exact le_add_of_nonneg_left (le_max_right _ 0)

private def chainPathCost {X : Type*} (w : X → X → ℝ) {n : ℕ} (p : Fin (n + 2) → X) : ℝ :=
  ∑ i : Fin (n + 1), w (p i.castSucc) (p i.succ)

private noncomputable def chainPathDist {X : Type*} (w : X → X → ℝ) (x y : X) : ℝ :=
  sInf { L : ℝ | ∃ (n : ℕ) (p : Fin (n + 2) → X),
    p 0 = x ∧ p (Fin.last (n + 1)) = y ∧ chainPathCost w p = L }

private lemma chainPathSet_nonempty {X : Type*} (w : X → X → ℝ) (x y : X) :
    { L : ℝ | ∃ (n : ℕ) (p : Fin (n + 2) → X),
      p 0 = x ∧ p (Fin.last (n + 1)) = y ∧ chainPathCost w p = L }.Nonempty :=
  ⟨w x y, 0, ![x, y], rfl, rfl, by simp [chainPathCost]⟩

private lemma chainPathSet_bddBelow {X : Type*} {w : X → X → ℝ}
    (hw_nn : ∀ a b : X, 0 ≤ w a b) (x y : X) :
    BddBelow { L : ℝ | ∃ (n : ℕ) (p : Fin (n + 2) → X),
      p 0 = x ∧ p (Fin.last (n + 1)) = y ∧ chainPathCost w p = L } := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, p, -, -, rfl⟩
  exact Finset.sum_nonneg fun i _ ↦ hw_nn _ _

private lemma chainPathDist_le_weight {X : Type*} {w : X → X → ℝ}
    (hw_nn : ∀ a b : X, 0 ≤ w a b) (x y : X) :
    chainPathDist w x y ≤ w x y :=
  csInf_le (chainPathSet_bddBelow hw_nn x y) ⟨0, ![x, y], rfl, rfl, by simp [chainPathCost]⟩

private lemma chainPathDist_nonneg {X : Type*} {w : X → X → ℝ}
    (hw_nn : ∀ a b : X, 0 ≤ w a b) (x y : X) :
    0 ≤ chainPathDist w x y :=
  le_csInf (chainPathSet_nonempty w x y) fun _ ⟨_, _, _, _, hL⟩ ↦
    hL ▸ Finset.sum_nonneg fun _ _ ↦ hw_nn _ _

private lemma chainPathDist_self {X : Type*} {w : X → X → ℝ}
    (hw_nn : ∀ a b : X, 0 ≤ w a b) (hw_self : ∀ a : X, w a a = 0) (x : X) :
    chainPathDist w x x = 0 :=
  le_antisymm ((chainPathDist_le_weight hw_nn x x).trans_eq (hw_self x))
    (chainPathDist_nonneg hw_nn x x)

private lemma chainPathDist_comm {X : Type*} {w : X → X → ℝ}
    (hw_comm : ∀ a b : X, w a b = w b a) (x y : X) :
    chainPathDist w x y = chainPathDist w y x := by
  have hset : { L : ℝ | ∃ (n : ℕ) (p : Fin (n + 2) → X),
      p 0 = x ∧ p (Fin.last (n + 1)) = y ∧ chainPathCost w p = L } =
      { L : ℝ | ∃ (n : ℕ) (p : Fin (n + 2) → X),
        p 0 = y ∧ p (Fin.last (n + 1)) = x ∧ chainPathCost w p = L } := by
    have hrev : ∀ {u v : X} {n : ℕ} (p : Fin (n + 2) → X),
        p 0 = u → p (Fin.last (n + 1)) = v →
        ∃ q : Fin (n + 2) → X, q 0 = v ∧ q (Fin.last (n + 1)) = u ∧
          chainPathCost w q = chainPathCost w p := by
      intro u v n p hp0 hplast
      refine ⟨fun i ↦ p i.rev, ?_, ?_, ?_⟩
      · simpa using hplast
      · simpa using hp0
      · dsimp only [chainPathCost]
        have hterm : ∀ i : Fin (n + 1),
            w (p i.castSucc.rev) (p i.succ.rev) =
              w (p i.rev.castSucc) (p i.rev.succ) := fun i ↦ by
          have h1 : i.castSucc.rev = i.rev.succ := by
            ext; simp [Fin.val_rev]; omega
          have h2 : i.succ.rev = i.rev.castSucc := by
            ext; simp [Fin.val_rev]
          rw [h1, h2, hw_comm]
        simp_rw [hterm]
        exact Equiv.sum_comp Fin.revPerm fun i ↦ w (p i.castSucc) (p i.succ)
    ext L
    exact ⟨fun ⟨n, p, hp0, hplast, hL⟩ ↦ let ⟨q, hq0, hqlast, hqcost⟩ := hrev p hp0 hplast
        ⟨n, q, hq0, hqlast, hqcost.trans hL⟩,
      fun ⟨n, p, hp0, hplast, hL⟩ ↦ let ⟨q, hq0, hqlast, hqcost⟩ := hrev p hp0 hplast
        ⟨n, q, hq0, hqlast, hqcost.trans hL⟩⟩
  simp only [chainPathDist, hset]

private lemma chainPathDist_triangle {X : Type*} {w : X → X → ℝ}
    (hw_nn : ∀ a b : X, 0 ≤ w a b) (x y z : X) :
    chainPathDist w x z ≤ chainPathDist w x y + chainPathDist w y z := by
  have hconcat : ∀ {n₁ n₂ : ℕ} (p₁ : Fin (n₁ + 2) → X) (p₂ : Fin (n₂ + 2) → X),
      p₁ 0 = x → p₁ (Fin.last (n₁ + 1)) = y →
      p₂ 0 = y → p₂ (Fin.last (n₂ + 1)) = z →
      chainPathDist w x z ≤ chainPathCost w p₁ + chainPathCost w p₂ := by
    intro n₁ n₂ p₁ p₂ hp10 hp1l hp20 hp2l
    let p : Fin ((n₁ + n₂ + 1) + 2) → X := fun i ↦
      if h : i.1 ≤ n₁ + 1 then p₁ ⟨i.1, Nat.lt_succ_of_le h⟩ else p₂ ⟨i.1 - (n₁ + 1), by omega⟩
    have hp0 : p 0 = x := by
      simpa [p] using hp10
    have hplast : p (Fin.last ((n₁ + n₂ + 1) + 1)) = z := by
      have hn : ¬ (n₁ + n₂ + 1 + 1 ≤ n₁ + 1) := by omega
      dsimp only [p]
      simp only [Fin.val_last, hn, ↓reduceDIte]
      have hidx : (⟨(n₁ + n₂ + 1 + 1) - (n₁ + 1), by omega⟩ : Fin (n₂ + 2)) =
          Fin.last (n₂ + 1) := by
        ext; simp; omega
      rw [hidx, hp2l]
    have hcost : chainPathCost w p = chainPathCost w p₁ + chainPathCost w p₂ := by
      dsimp only [chainPathCost]
      have hlen : (n₁ + n₂ + 1) + 1 = (n₁ + 1) + (n₂ + 1) := by omega
      let g : Fin ((n₁ + 1) + (n₂ + 1)) → ℝ := fun j ↦
        w (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩)
      have hcast : (∑ i : Fin ((n₁ + n₂ + 1) + 1), w (p i.castSucc) (p i.succ)) =
          ∑ j : Fin ((n₁ + 1) + (n₂ + 1)), g j := by
        refine Equiv.sum_comp (finCongr hlen.symm) _ |>.symm.trans ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rfl
      rw [hcast, Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : (Fin.castAdd (n₂ + 1) j).1 ≤ n₁ + 1 := j.isLt.le
        have h2 : (Fin.castAdd (n₂ + 1) j).1 + 1 ≤ n₁ + 1 := j.isLt
        dsimp only [g, p]
        simp only [h1, h2, ↓reduceDIte]
        rfl
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [g, p]
        have h2 : ¬ ((Fin.natAdd (n₁ + 1) k).1 + 1 ≤ n₁ + 1) := by
          change ¬ (n₁ + 1 + k.1 + 1 ≤ n₁ + 1)
          omega
        simp only [h2, ↓reduceDIte]
        have hidx2 : (⟨(Fin.natAdd (n₁ + 1) k).1 + 1 - (n₁ + 1), by omega⟩ : Fin (n₂ + 2)) =
            k.succ := by
          ext; change n₁ + 1 + k.1 + 1 - (n₁ + 1) = k.1 + 1; omega
        rw [hidx2]
        by_cases hk0 : k.1 = 0
        · have h1 : (Fin.natAdd (n₁ + 1) k).1 ≤ n₁ + 1 := by
            change n₁ + 1 + k.1 ≤ n₁ + 1; omega
          simp only [h1, ↓reduceDIte]
          have hlast1 : (⟨(Fin.natAdd (n₁ + 1) k).1, Nat.lt_succ_of_le h1⟩ : Fin (n₁ + 2)) =
              Fin.last (n₁ + 1) := by
            ext; change n₁ + 1 + k.1 = n₁ + 1; omega
          have hkzero : k.castSucc = 0 := by ext; simp [hk0]
          rw [hlast1, hp1l, ← hp20, hkzero]
        · have h1 : ¬ (Fin.natAdd (n₁ + 1) k).1 ≤ n₁ + 1 := by
            change ¬ (n₁ + 1 + k.1 ≤ n₁ + 1); omega
          simp only [h1, ↓reduceDIte]
          have hidx1 : (⟨(Fin.natAdd (n₁ + 1) k).1 - (n₁ + 1), by omega⟩ : Fin (n₂ + 2)) =
              k.castSucc := by
            ext; change n₁ + 1 + k.1 - (n₁ + 1) = k.1; omega
          rw [hidx1]
    rw [← hcost]
    exact csInf_le (chainPathSet_bddBelow hw_nn x z) ⟨n₁ + n₂ + 1, p, hp0, hplast, rfl⟩
  have h1 : ∀ {n₁ : ℕ} (p₁ : Fin (n₁ + 2) → X),
      p₁ 0 = x → p₁ (Fin.last (n₁ + 1)) = y →
      chainPathDist w x z - chainPathCost w p₁ ≤ chainPathDist w y z := by
    intro n₁ p₁ hp10 hp1l
    refine le_csInf (chainPathSet_nonempty w y z) ?_
    rintro _ ⟨n₂, p₂, hp20, hp2l, rfl⟩
    linarith [hconcat p₁ p₂ hp10 hp1l hp20 hp2l]
  have h2 : chainPathDist w x z - chainPathDist w y z ≤ chainPathDist w x y := by
    refine le_csInf (chainPathSet_nonempty w x y) ?_
    rintro _ ⟨n₁, p₁, hp10, hp1l, rfl⟩
    linarith [h1 p₁ hp10 hp1l]
  linarith

private lemma quotient_modulus_le_chainPathDist {X : Type*} [TopologicalSpace X]
    {R : Set (X × X)} {hRe : Equivalence (fun x y ↦ (x, y) ∈ R)} {d : R → ℝ}
    (hd : IsContinuousFiberwiseMetric hRe d) (dHat : C(X × X, ℝ))
    (r₀ : TopologicalSpace.CompatibleMetric (Quotient (setoidOfRel R hRe)))
    {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφ_mono : Monotone φ)
    (hφ_sub : ∀ a b : ℝ, φ (a + b) ≤ φ a + φ b) (x y : X) :
    φ (r₀ ⟦x⟧ ⟦y⟧) ≤
      chainPathDist (chainEdgeWeight hRe d dHat r₀ φ) x y := by
  let w := chainEdgeWeight hRe d dHat r₀ φ
  have hpath : ∀ (n : ℕ) (p : Fin (n + 2) → X),
      φ (r₀ ⟦p 0⟧ ⟦p (Fin.last (n + 1))⟧) ≤ chainPathCost w p := by
    intro n
    induction n with
    | zero =>
      intro p
      simpa [chainPathCost] using
        quotient_modulus_le_chainEdgeWeight hd dHat r₀ hφ0 (p 0) (p 1)
    | succ n ih =>
      intro p
      let p' : Fin (n + 2) → X := fun i ↦ p i.castSucc
      have htri : r₀ ⟦p 0⟧ ⟦p (Fin.last (n + 2))⟧ ≤
          r₀ ⟦p 0⟧ ⟦p (Fin.last (n + 1)).castSucc⟧ +
          r₀ ⟦p (Fin.last (n + 1)).castSucc⟧ ⟦p (Fin.last (n + 2))⟧ :=
        r₀.dist_triangle _ _ _
      have hφ_le : φ (r₀ ⟦p 0⟧ ⟦p (Fin.last (n + 2))⟧) ≤
          φ (r₀ ⟦p' 0⟧ ⟦p' (Fin.last (n + 1))⟧) +
          φ (r₀ ⟦p (Fin.last (n + 1)).castSucc⟧ ⟦p (Fin.last (n + 2))⟧) :=
        (hφ_mono htri).trans (hφ_sub _ _)
      have hcost : chainPathCost w p =
          chainPathCost w p' + w (p (Fin.last (n + 1)).castSucc) (p (Fin.last (n + 2))) := by
        dsimp only [chainPathCost]
        rw [Fin.sum_univ_castSucc, Fin.succ_last]
        rfl
      have hlast : φ (r₀ ⟦p (Fin.last (n + 1)).castSucc⟧ ⟦p (Fin.last (n + 2))⟧) ≤
          w (p (Fin.last (n + 1)).castSucc) (p (Fin.last (n + 2))) :=
        quotient_modulus_le_chainEdgeWeight hd dHat r₀ hφ0 _ _
      linarith [ih p', hφ_le, hcost, hlast]
  refine le_csInf (chainPathSet_nonempty w x y) ?_
  rintro _ ⟨n, p, rfl, rfl, rfl⟩
  exact hpath n p

private lemma chainPathCost_ge_chain {X : Type*} [TopologicalSpace X]
    {R : Set (X × X)} {hRe : Equivalence (fun x y ↦ (x, y) ∈ R)} {d : R → ℝ}
    (hd : IsContinuousFiberwiseMetric hRe d) (dHat : C(X × X, ℝ))
    (r₀ : TopologicalSpace.CompatibleMetric (Quotient (setoidOfRel R hRe)))
    (φ : ℝ → ℝ) (n : ℕ) (p : Fin (n + 2) → X) :
    ∃ (k : ℕ) (u v : Fin (k + 1) → X) (hR : ∀ i : Fin (k + 1), (u i, v i) ∈ R),
      u 0 = p 0 ∧ v (Fin.last k) = p (Fin.last (n + 1)) ∧
      (∑ i : Fin (k + 1), d ⟨(u i, v i), hR i⟩) +
        ∑ j : Fin k, (max (dHat (v j.castSucc, u j.succ)) 0 +
          φ (r₀ ⟦v j.castSucc⟧ ⟦u j.succ⟧)) ≤
        chainPathCost (chainEdgeWeight hRe d dHat r₀ φ) p := by
  let w := chainEdgeWeight hRe d dHat r₀ φ
  induction n with
  | zero =>
    by_cases h01 : (p 0, p 1) ∈ R
    · refine ⟨0, fun _ ↦ p 0, fun _ ↦ p 1, fun _ ↦ h01, rfl, rfl, ?_⟩
      simp [chainPathCost, chainEdgeWeight_of_mem h01]
    · refine ⟨1, ![p 0, p 1], ![p 0, p 1], fun i ↦ ?_, rfl, rfl, ?_⟩
      · fin_cases i
        · exact hRe.refl (p 0)
        · exact hRe.refl (p 1)
      · simp [chainPathCost, chainEdgeWeight_of_not_mem h01, hd.dist_self]
  | succ n ih =>
    let p' : Fin (n + 2) → X := fun i ↦ p i.castSucc
    obtain ⟨k, u, v, hR, hu0, hvlast, hbound⟩ := ih p'
    let z : X := p (Fin.last (n + 1)).castSucc
    let y : X := p (Fin.last (n + 2))
    have hz : v (Fin.last k) = z := hvlast
    have hcost : chainPathCost w p = chainPathCost w p' + w z y := by
      dsimp only [chainPathCost]
      rw [Fin.sum_univ_castSucc, Fin.succ_last]
      rfl
    by_cases hzy : (z, y) ∈ R
    · let u' : Fin (k + 1) → X := u
      let v' : Fin (k + 1) → X := Function.update v (Fin.last k) y
      have hR' : ∀ i : Fin (k + 1), (u' i, v' i) ∈ R := fun i ↦ by
        dsimp only [u', v']
        by_cases hi : i = Fin.last k
        · subst hi
          rw [Function.update_self]
          exact hRe.trans (hR (Fin.last k)) (hz ▸ hzy)
        · rw [Function.update_of_ne hi]
          exact hR i
      have hv'last : v' (Fin.last k) = y := Function.update_self (Fin.last k) y v
      have hgap_eq :
          (∑ j : Fin k, (max (dHat (v' j.castSucc, u' j.succ)) 0 +
            φ (r₀ ⟦v' j.castSucc⟧ ⟦u' j.succ⟧))) =
          ∑ j : Fin k, (max (dHat (v j.castSucc, u j.succ)) 0 +
            φ (r₀ ⟦v j.castSucc⟧ ⟦u j.succ⟧)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hne : j.castSucc ≠ Fin.last k := Fin.castSucc_lt_last j |>.ne
        simp only [u', v', Function.update_of_ne hne]
      have hpair_le :
          (∑ i : Fin (k + 1), d ⟨(u' i, v' i), hR' i⟩) ≤
            (∑ i : Fin (k + 1), d ⟨(u i, v i), hR i⟩) + w z y := by
        rw [Fin.sum_univ_castSucc (fun i ↦ d ⟨(u' i, v' i), hR' i⟩)]
        rw [Fin.sum_univ_castSucc (fun i ↦ d ⟨(u i, v i), hR i⟩)]
        have hprefix :
            (∑ i : Fin k, d ⟨(u' i.castSucc, v' i.castSucc), hR' i.castSucc⟩) =
              ∑ i : Fin k, d ⟨(u i.castSucc, v i.castSucc), hR i.castSucc⟩ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hne : i.castSucc ≠ Fin.last k := Fin.castSucc_lt_last i |>.ne
          congr 1
          exact Subtype.ext (Prod.ext rfl (Function.update_of_ne hne y v))
        have hlast_le :
            d ⟨(u' (Fin.last k), v' (Fin.last k)), hR' (Fin.last k)⟩ ≤
              d ⟨(u (Fin.last k), v (Fin.last k)), hR (Fin.last k)⟩ + w z y := by
          have hvz : (v (Fin.last k), y) ∈ R := hz ▸ hzy
          have htri := hd.dist_triangle (hR (Fin.last k)) hvz
          have heqL :
              d ⟨(u' (Fin.last k), v' (Fin.last k)), hR' (Fin.last k)⟩ =
                d ⟨(u (Fin.last k), y), hRe.trans (hR (Fin.last k)) hvz⟩ := by
            congr 1
            exact Subtype.ext (Prod.ext rfl hv'last)
          have heqR : d ⟨(v (Fin.last k), y), hvz⟩ = w z y := by
            dsimp only [w]
            rw [chainEdgeWeight_of_mem hzy]
            congr 1
            exact Subtype.ext (Prod.ext hz rfl)
          linarith
        linarith
      refine ⟨k, u', v', hR', hu0, hv'last, ?_⟩
      linarith
    · let u' : Fin (k + 2) → X := Fin.snoc u y
      let v' : Fin (k + 2) → X := Fin.snoc v y
      have hR' : ∀ i : Fin (k + 2), (u' i, v' i) ∈ R := fun i ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [u', v'] using hRe.refl y
        · simpa [u', v'] using hR j
      have hu'0 : u' 0 = p 0 := by
        change u' (0 : Fin (k + 1)).castSucc = p 0
        simpa [u', p'] using hu0
      have hv'last : v' (Fin.last (k + 1)) = y := by
        simp [v']
      have hpair_eq :
          (∑ i : Fin (k + 2), d ⟨(u' i, v' i), hR' i⟩) =
            ∑ i : Fin (k + 1), d ⟨(u i, v i), hR i⟩ := by
        rw [Fin.sum_univ_castSucc]
        have hprefix :
            (∑ i : Fin (k + 1), d ⟨(u' i.castSucc, v' i.castSucc), hR' i.castSucc⟩) =
              ∑ i : Fin (k + 1), d ⟨(u i, v i), hR i⟩ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          exact Subtype.ext (Prod.ext (by simp [u']) (by simp [v']))
        have hlast0 : d ⟨(u' (Fin.last (k + 1)), v' (Fin.last (k + 1))), hR' (Fin.last (k + 1))⟩ =
            0 := by
          have heq :
              d ⟨(u' (Fin.last (k + 1)), v' (Fin.last (k + 1))), hR' (Fin.last (k + 1))⟩ =
                d ⟨(y, y), hRe.refl y⟩ := by
            congr 1
            exact Subtype.ext (Prod.ext (by simp [u']) (by simp [v']))
          rw [heq, hd.dist_self y]
        linarith
      have hgap_eq :
          (∑ j : Fin (k + 1), (max (dHat (v' j.castSucc, u' j.succ)) 0 +
            φ (r₀ ⟦v' j.castSucc⟧ ⟦u' j.succ⟧))) =
            (∑ j : Fin k, (max (dHat (v j.castSucc, u j.succ)) 0 +
              φ (r₀ ⟦v j.castSucc⟧ ⟦u j.succ⟧))) + w z y := by
        rw [Fin.sum_univ_castSucc]
        have hprefix :
            (∑ j : Fin k, (max (dHat (v' j.castSucc.castSucc, u' j.castSucc.succ)) 0 +
              φ (r₀ ⟦v' j.castSucc.castSucc⟧ ⟦u' j.castSucc.succ⟧))) =
              ∑ j : Fin k, (max (dHat (v j.castSucc, u j.succ)) 0 +
                φ (r₀ ⟦v j.castSucc⟧ ⟦u j.succ⟧)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj1 : v' j.castSucc.castSucc = v j.castSucc := by simp [v']
          have hj2 : u' j.castSucc.succ = u j.succ := by
            simp [u', Fin.snoc]
            congr 1
          rw [hj1, hj2]
        have hlast_gap :
            max (dHat (v' (Fin.last k).castSucc, u' (Fin.last k).succ)) 0 +
              φ (r₀ ⟦v' (Fin.last k).castSucc⟧ ⟦u' (Fin.last k).succ⟧) = w z y := by
          have hv_end : v' (Fin.last k).castSucc = z := by
            simp [v', hz]
          have hu_end : u' (Fin.last k).succ = y := by
            change u' (Fin.last (k + 1)) = y
            simp [u']
          rw [hv_end, hu_end, ← chainEdgeWeight_of_not_mem hzy]
        linarith
      refine ⟨k + 1, u', v', hR', hu'0, hv'last, ?_⟩
      linarith

/-- Every continuous family of fiberwise metrics `d : R → ℝ` on a closed equivalence relation
`R ⊆ X × X` over a compact metrizable space `X` extends to a compatible metric on `X`. -/
theorem metric_extension_of_isClosed_equivalence
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    {R : Set (X × X)} (hRc : IsClosed R) (hRe : Equivalence (fun x y ↦ (x, y) ∈ R))
    {d : R → ℝ} (hd : IsContinuousFiberwiseMetric hRe d) :
    ∃ dHat : TopologicalSpace.CompatibleMetric X,
      ∀ (x y : X) (hxy : (x, y) ∈ R), dHat x y = d ⟨(x, y), hxy⟩ := by
  by_cases hne : Nonempty X
  · have _ : T2Space X := inferInstance
    have _ : TopologicalSpace.MetrizableSpace (Quotient (setoidOfRel R hRe)) :=
      TopologicalSpace.CompatibleMetric.metrizableSpace_quotient_of_isClosed (setoidOfRel R hRe) hRc
    obtain ⟨r₀⟩ := (TopologicalSpace.CompatibleMetric.nonempty_iff_metrizableSpace
      (X := Quotient (setoidOfRel R hRe))).mpr inferInstance
    obtain ⟨dHat₀, hdHat₀⟩ := ContinuousMap.exists_restrict_eq hRc ⟨d, hd.continuous⟩
    let dHat : C(X × X, ℝ) :=
      ⟨fun p : X × X ↦ (dHat₀ p + dHat₀ (p.2, p.1)) / 2,
        (dHat₀.continuous.add (dHat₀.continuous.comp continuous_swap)).div_const 2⟩
    have hdHat_eq : ∀ (x y : X) (hxy : (x, y) ∈ R), dHat (x, y) = d ⟨(x, y), hxy⟩ := by
      intro x y hxy
      have h1 : dHat₀ (x, y) = d ⟨(x, y), hxy⟩ := DFunLike.congr_fun hdHat₀ ⟨(x, y), hxy⟩
      have h2 : dHat₀ (y, x) = d ⟨(x, y), hxy⟩ :=
        (DFunLike.congr_fun hdHat₀ ⟨(y, x), hRe.symm hxy⟩).trans (hd.dist_comm hxy).symm
      dsimp only [dHat, ContinuousMap.coe_mk]
      rw [h1, h2]
      ring
    have hdHat_symm : ∀ x y : X, dHat (x, y) = dHat (y, x) := fun x y ↦ by
      dsimp only [dHat, ContinuousMap.coe_mk]
      ring
    obtain ⟨φ, hφ_cont, hφ0, hφ_nn, hφ_pos, hφ_mono, hφ_sub, hφ_chain⟩ :=
      exists_chain_modulus hRc hRe hd dHat hdHat_eq r₀
    let w := chainEdgeWeight hRe d dHat r₀ φ
    have hw_nn : ∀ a b : X, 0 ≤ w a b :=
      chainEdgeWeight_nonneg hd dHat r₀ hφ_nn
    have hw_self : ∀ a : X, w a a = 0 :=
      chainEdgeWeight_self hd dHat r₀ φ
    have hw_comm : ∀ a b : X, w a b = w b a :=
      chainEdgeWeight_comm hd hdHat_symm r₀ φ
    let distFun : X → X → ℝ := chainPathDist w
    have hdist_self : ∀ x : X, distFun x x = 0 := chainPathDist_self hw_nn hw_self
    have hdist_comm : ∀ x y : X, distFun x y = distFun y x := chainPathDist_comm hw_comm
    have hdist_tri : ∀ x y z : X, distFun x z ≤ distFun x y + distFun y z :=
      chainPathDist_triangle hw_nn
    have hdist_ext : ∀ (x y : X) (hxy : (x, y) ∈ R), distFun x y = d ⟨(x, y), hxy⟩ := by
      intro x y hxy
      refine le_antisymm ?_ ?_
      · exact (chainPathDist_le_weight hw_nn x y).trans_eq (chainEdgeWeight_of_mem hxy)
      · refine le_csInf (chainPathSet_nonempty w x y) ?_
        rintro _ ⟨n, p, hp0, hplast, rfl⟩
        obtain ⟨k, u, v, hR, hu0, hvlast, hbound⟩ :=
          chainPathCost_ge_chain hd dHat r₀ φ n p
        have hEnd : (u 0, v (Fin.last k)) ∈ R := by
          rw [hu0, hvlast, hp0, hplast]
          exact hxy
        have hchain := hφ_chain k u v hR hEnd
        have hd_eq : d ⟨(u 0, v (Fin.last k)), hEnd⟩ = d ⟨(x, y), hxy⟩ := by
          congr 1
          exact Subtype.ext (Prod.ext (hu0.trans hp0) (hvlast.trans hplast))
        rw [chainExcess_def] at hchain
        simp_rw [chainGap_def] at hchain
        rw [Finset.sum_add_distrib] at hbound
        linarith
    have hdist_eq : ∀ ⦃x y : X⦄, distFun x y = 0 → x = y := by
      intro x y h0
      have hq_le : φ (r₀ ⟦x⟧ ⟦y⟧) ≤ 0 :=
        (quotient_modulus_le_chainPathDist hd dHat r₀ hφ0 hφ_mono hφ_sub x y).trans_eq h0
      have hr0_zero : r₀ ⟦x⟧ ⟦y⟧ = 0 := by
        by_contra hne0
        have hr0_pos : 0 < r₀ ⟦x⟧ ⟦y⟧ :=
          lt_of_le_of_ne (r₀.dist_nonneg ⟦x⟧ ⟦y⟧) (Ne.symm hne0)
        linarith [hφ_pos _ hr0_pos]
      have hxy : (x, y) ∈ R := Quotient.exact (r₀.eq_of_dist_eq_zero hr0_zero)
      have hd0 : d ⟨(x, y), hxy⟩ = 0 := (hdist_ext x y hxy).symm.trans h0
      exact hd.eq_of_dist_eq_zero hxy hd0
    let U : X → X → ℝ := fun x y ↦ max (dHat (x, y)) 0 + φ (r₀ ⟦x⟧ ⟦y⟧)
    have hU_cont : Continuous (fun p : X × X ↦ U p.1 p.2) := by
      let mr₀ : MetricSpace (Quotient (setoidOfRel R hRe)) := r₀.toMetricSpace
      have hr₀_cont : Continuous
          (fun q : Quotient (setoidOfRel R hRe) × Quotient (setoidOfRel R hRe) ↦ r₀ q.1 q.2) :=
        @continuous_dist _ mr₀.toPseudoMetricSpace
      have hr₀_comp : Continuous (fun p : X × X ↦ r₀ ⟦p.1⟧ ⟦p.2⟧) :=
        hr₀_cont.comp (continuous_quotient_mk'.prodMap continuous_quotient_mk')
      exact ((dHat.continuous.max continuous_const).add (hφ_cont.comp hr₀_comp))
    have hU_self : ∀ x : X, U x x = 0 := fun x ↦ by
      dsimp only [U]
      rw [hdHat_eq x x (hRe.refl x), hd.dist_self x, r₀.dist_self, hφ0]
      simp
    have hdist_le_U : ∀ x y : X, distFun x y ≤ U x y := fun x y ↦
      (chainPathDist_le_weight hw_nn x y).trans
        (chainEdgeWeight_le_upper hd hdHat_eq r₀ hφ0 x y)
    have hdist_cont : Continuous (fun p : X × X ↦ distFun p.1 p.2) := by
      refine continuous_iff_continuousAt.mpr fun ⟨x₀, y₀⟩ ↦ ?_
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hx₀_open : IsOpen {x : X | U x₀ x < ε / 2} :=
        isOpen_Iio.preimage (hU_cont.comp (continuous_const.prodMk continuous_id))
      have hy₀_open : IsOpen {y : X | U y₀ y < ε / 2} :=
        isOpen_Iio.preimage (hU_cont.comp (continuous_const.prodMk continuous_id))
      have hnhds : {x : X | U x₀ x < ε / 2} ×ˢ {y : X | U y₀ y < ε / 2} ∈ 𝓝 (x₀, y₀) :=
        (hx₀_open.prod hy₀_open).mem_nhds
          ⟨by simp [hU_self, half_pos hε], by simp [hU_self, half_pos hε]⟩
      refine Filter.mem_of_superset hnhds ?_
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      change dist (distFun x y) (distFun x₀ y₀) < ε
      rw [Real.dist_eq]
      have hdx : distFun x₀ x < ε / 2 := (hdist_le_U x₀ x).trans_lt hx
      have hdy : distFun y₀ y < ε / 2 := (hdist_le_U y₀ y).trans_lt hy
      have htri1 : distFun x y ≤ distFun x₀ x + distFun x₀ y₀ + distFun y₀ y := by
        have h1 := hdist_tri x x₀ y
        have h2 := hdist_tri x₀ y₀ y
        rw [hdist_comm x x₀] at h1
        linarith
      have htri2 : distFun x₀ y₀ ≤ distFun x₀ x + distFun x y + distFun y₀ y := by
        have h1 := hdist_tri x₀ x y₀
        have h2 := hdist_tri x y y₀
        rw [hdist_comm y y₀] at h2
        linarith
      have habs : |distFun x y - distFun x₀ y₀| ≤ distFun x₀ x + distFun y₀ y :=
        abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      linarith
    exact ⟨TopologicalSpace.CompatibleMetric.ofContinuous
      distFun hdist_self hdist_eq hdist_comm hdist_tri hdist_cont, hdist_ext⟩
  · have _ : IsEmpty X := not_nonempty_iff.mp hne
    exact ⟨TopologicalSpace.CompatibleMetric.ofContinuous (fun _ _ ↦ 0)
      (fun x ↦ isEmptyElim x) (fun x ↦ isEmptyElim x) (fun x ↦ isEmptyElim x)
      (fun x ↦ isEmptyElim x) continuous_const,
      fun x ↦ isEmptyElim x⟩

/-- `MetricSpace` formulation of `metric_extension_of_isClosed_equivalence`: every continuous
family of fiberwise metrics `d : R → ℝ` on a closed equivalence relation `R ⊆ X × X` over a
compact metrizable space `X` extends to a `MetricSpace X` generating the topology of `X`. -/
theorem exists_metricSpace_extension_of_isClosed_equivalence
    {X : Type*} [t : TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    {R : Set (X × X)} (hRc : IsClosed R) (hRe : Equivalence (fun x y ↦ (x, y) ∈ R))
    {d : R → ℝ} (hd : IsContinuousFiberwiseMetric hRe d) :
    ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = t ∧
      ∀ (x y : X) (hxy : (x, y) ∈ R), @Dist.dist X m.toDist x y = d ⟨(x, y), hxy⟩ := by
  obtain ⟨dHat, hdHat⟩ := metric_extension_of_isClosed_equivalence hRc hRe hd
  exact ⟨dHat.toMetricSpace, dHat.toMetricSpace_toTopologicalSpace, hdHat⟩

end PathMetricExtension

end Papers.arxiv_2610_00344
