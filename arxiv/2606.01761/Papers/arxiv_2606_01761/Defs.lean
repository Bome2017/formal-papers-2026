module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Jie Ma, Oleg Pikhurko, "A note on
   the Ratio and Inertia Bounds for the $k$-Independence Number", arXiv:2606.01761,
   https://arxiv.org/abs/2606.01761. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralSDP
import PaperLib.Analysis.Matrix.HermitianSpectralCount

/-!
# Definitions for the Ratio and Inertia Bounds for the $k$-Independence Number

This module defines the Abiad--Coutinho--Fiol spectral inertia and ratio bounds
$\mathcal{I}_k(G)$ and $\mathcal{R}_k(G)$, the Lovász $\vartheta$-function matrix sets
$\mathcal{L}_G$ and $\mathcal{L}^*_G$, the Calderbank--Frankl weighted inertia bound
$n_{\ge 0}(G)$ and its diagonal-shifted relaxation $n^*_{\ge 0}(G)$, and same-size descending
Hermitian eigenvalue interlacing.

## Main declarations

- `Papers.arxiv_2606_01761.polyDiagMax`, `Papers.arxiv_2606_01761.polyDiagMin`,
  `Papers.arxiv_2606_01761.polyEigRestMin`: the polynomial diagonal extrema $W(p)$, $w(p)$ and
  remaining-eigenvalue minimum $\lambda(p)$.
- `Papers.arxiv_2606_01761.polyInertiaBound`, `Papers.arxiv_2606_01761.acfInertiaBound`:
  the Abiad--Coutinho--Fiol inertia bound $\mathcal{I}^p_k(G)$ and $\mathcal{I}_k(G)$.
- `Papers.arxiv_2606_01761.IsRatioFeasiblePoly`, `Papers.arxiv_2606_01761.polyRatioBound`,
  `Papers.arxiv_2606_01761.acfRatioBound`: the Abiad--Coutinho--Fiol ratio bound
  $\mathcal{R}^p_k(G)$ and $\mathcal{R}_k(G)$ (taking value $\top$ in `WithTop ℝ` when the
  feasible polynomial set is empty).
- `Papers.arxiv_2606_01761.lovaszThetaMatSet`,
  `Papers.arxiv_2606_01761.lovaszThetaStarMatSet`: the symmetric matrix families $\mathcal{L}_G$
  and $\mathcal{L}^*_G$.
- `Papers.arxiv_2606_01761.weightedInertiaBound`,
  `Papers.arxiv_2606_01761.shiftInertiaScore`,
  `Papers.arxiv_2606_01761.weightedAdjStarMatSet`,
  `Papers.arxiv_2606_01761.weightedInertiaStarBound`: the weighted inertia bound $n_{\ge 0}(G)$,
  the score $f(X, t)$, the relaxed weighted adjacency set $\mathcal{H}^*_G$, and
  $n^*_{\ge 0}(G)$.
- `Papers.arxiv_2606_01761.InterlacesDesc`: same-size descending eigenvalue interlacing for
  Hermitian matrices.

## Source correspondence

Corresponds to definitions in `paper.tex`:
- Section 1 (`\eqref{eq:wpWp}`, `\eqref{eq:ACF-ratio}`, `\eqref{eq:Theta1}`, $\mathcal{H}_G$,
  $n_{\ge 0}(G)$)
- Section 2 (descending interlacing, $\mathcal{L}^*_G$, $f(X, t)$, $\mathcal{H}^*_G$,
  $n^*_{\ge 0}(G)$)

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_2606_01761

/-! ### 1. Abiad--Coutinho--Fiol Polynomial Spectral Parameters -/

section ACFParameters

/-- Maximum diagonal entry $W(p) := \max_{u \in V} (p(A_G))_{u,u}$ of $p(A_G)$. -/
noncomputable def polyDiagMax {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun u : V ↦
    (Polynomial.aeval (G.adjMatrix ℝ) p) u u

/-- Definitional expansion of `polyDiagMax`. -/
theorem polyDiagMax_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) :
    polyDiagMax G p =
      Finset.univ.sup' Finset.univ_nonempty fun u : V ↦
        (Polynomial.aeval (G.adjMatrix ℝ) p) u u :=
  rfl

/-- Every diagonal entry of $p(A_G)$ is at most `polyDiagMax G p`. -/
theorem aeval_adjMatrix_diag_le_polyDiagMax {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) (u : V) :
    (Polynomial.aeval (G.adjMatrix ℝ) p) u u ≤ polyDiagMax G p :=
  Finset.le_sup' (fun v : V ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) v v) (Finset.mem_univ u)

/-- Upper bound characterization for `polyDiagMax G p`. -/
@[simp, grind =]
theorem polyDiagMax_le_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p : ℝ[X]} {c : ℝ} :
    polyDiagMax G p ≤ c ↔ ∀ u : V, (Polynomial.aeval (G.adjMatrix ℝ) p) u u ≤ c := by
  simp [polyDiagMax_def]

/-- Minimum diagonal entry $w(p) := \min_{u \in V} (p(A_G))_{u,u}$ of $p(A_G)$. -/
noncomputable def polyDiagMin {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun u : V ↦
    (Polynomial.aeval (G.adjMatrix ℝ) p) u u

/-- Definitional expansion of `polyDiagMin`. -/
theorem polyDiagMin_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) :
    polyDiagMin G p =
      Finset.univ.inf' Finset.univ_nonempty fun u : V ↦
        (Polynomial.aeval (G.adjMatrix ℝ) p) u u :=
  rfl

/-- `polyDiagMin G p` is at most every diagonal entry of $p(A_G)$. -/
theorem polyDiagMin_le_aeval_adjMatrix_diag {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) (u : V) :
    polyDiagMin G p ≤ (Polynomial.aeval (G.adjMatrix ℝ) p) u u :=
  Finset.inf'_le (fun v : V ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) v v) (Finset.mem_univ u)

/-- Lower bound characterization for `polyDiagMin G p`. -/
@[simp, grind =]
theorem le_polyDiagMin_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p : ℝ[X]} {c : ℝ} :
    c ≤ polyDiagMin G p ↔ ∀ u : V, c ≤ (Polynomial.aeval (G.adjMatrix ℝ) p) u u := by
  simp [polyDiagMin_def]

/-- Minimum $\lambda(p) := \min_{i \in [2, n]} p(\lambda_i(A_G))$ in `WithTop ℝ`, taking value
`⊤` when $|V| \le 1$. -/
noncomputable def polyEigRestMin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) : WithTop ℝ :=
  (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 1 ≤ i.val).inf fun i ↦
    WithTop.some (p.eval (G.adjEigenvalues i))

/-- Definitional expansion of `polyEigRestMin`. -/
theorem polyEigRestMin_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) :
    polyEigRestMin G p =
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 1 ≤ i.val).inf fun i ↦
        WithTop.some (p.eval (G.adjEigenvalues i)) :=
  rfl

/-- Lower bound characterization of `polyEigRestMin G p`. -/
@[simp, grind =]
theorem le_polyEigRestMin_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p : ℝ[X]} {c : WithTop ℝ} :
    c ≤ polyEigRestMin G p ↔
      ∀ i : Fin (Fintype.card V), 1 ≤ i.val →
        c ≤ WithTop.some (p.eval (G.adjEigenvalues i)) := by
  simp [polyEigRestMin_def]

/-- For every non-leading eigenvalue index $i$ ($1 \le i$), `polyEigRestMin G p` is at most
$p(\lambda_i(A_G))$. -/
theorem polyEigRestMin_le_eval {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X])
    {i : Fin (Fintype.card V)} (hi : 1 ≤ i.val) :
    polyEigRestMin G p ≤ WithTop.some (p.eval (G.adjEigenvalues i)) :=
  Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- When $|V| \le 1$, there are no indices $i \ge 1$ and `polyEigRestMin G p = ⊤`. -/
theorem polyEigRestMin_eq_top_of_card_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V ≤ 1) (p : ℝ[X]) :
    polyEigRestMin G p = ⊤ := by
  have hemp : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 1 ≤ i.val) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have h1 := (Finset.mem_filter.mp hi).2
    have hlt := i.isLt
    omega
  rw [polyEigRestMin_def, hemp, Finset.inf_empty]

/-- When $2 \le |V|$, `polyEigRestMin G p` is a finite real number attained at some
index $i \ge 1$. -/
theorem exists_polyEigRestMin_eq_coe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) (p : ℝ[X]) :
    ∃ l : ℝ, polyEigRestMin G p = (l : WithTop ℝ) ∧
      (∀ i : Fin (Fintype.card V), 1 ≤ i.val → l ≤ p.eval (G.adjEigenvalues i)) ∧
      ∃ i : Fin (Fintype.card V), 1 ≤ i.val ∧ p.eval (G.adjEigenvalues i) = l := by
  let s : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 1 ≤ i.val
  have hs : s.Nonempty := ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  let l : ℝ := s.inf' hs fun i ↦ p.eval (G.adjEigenvalues i)
  have hl_eq : polyEigRestMin G p = (l : WithTop ℝ) := by
    rw [polyEigRestMin_def]
    refine le_antisymm ?_ ?_
    · obtain ⟨i₀, hi₀, hi₀_eq⟩ :=
        Finset.exists_mem_eq_inf' hs (fun i ↦ p.eval (G.adjEigenvalues i))
      exact (Finset.inf_le hi₀).trans (le_of_eq (congrArg ((↑) : ℝ → WithTop ℝ) hi₀_eq.symm))
    · rw [Finset.le_inf_iff]
      intro i hi
      exact WithTop.coe_le_coe.mpr (Finset.inf'_le (fun j ↦ p.eval (G.adjEigenvalues j)) hi)
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hs (fun i ↦ p.eval (G.adjEigenvalues i))
  refine ⟨l, hl_eq, fun i hi ↦ ?_, i₀, (Finset.mem_filter.mp hi₀).2, hi₀_eq.symm⟩
  exact Finset.inf'_le (fun j ↦ p.eval (G.adjEigenvalues j))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a fixed polynomial $p$, the Abiad--Coutinho--Fiol inertia bound
$\mathcal{I}^p_k(G) := \min(|\{i : p(\lambda_i(A)) \ge w(p)\}|,
|\{i : p(\lambda_i(A)) \le W(p)\}|)$. -/
noncomputable def polyInertiaBound [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ[X]) : ℕ :=
  min #{i : Fin (Fintype.card V) | polyDiagMin G p ≤ p.eval (G.adjEigenvalues i)}
      #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) ≤ polyDiagMax G p}

/-- Definitional expansion of `polyInertiaBound`. -/
theorem polyInertiaBound_def [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) :
    polyInertiaBound G p =
      min #{i : Fin (Fintype.card V) | polyDiagMin G p ≤ p.eval (G.adjEigenvalues i)}
          #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) ≤ polyDiagMax G p} :=
  rfl

/-- The Abiad--Coutinho--Fiol inertia bound
$\mathcal{I}_k(G) := \min_{p \in \mathbb{R}_k[x]} \mathcal{I}^p_k(G)$. -/
noncomputable def acfInertiaBound [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : ℕ :=
  sInf ((polyInertiaBound G) '' {p : ℝ[X] | p.degree ≤ (k : WithBot ℕ)})

/-- Definitional expansion of `acfInertiaBound`. -/
theorem acfInertiaBound_def [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    acfInertiaBound G k = sInf ((polyInertiaBound G) '' {p : ℝ[X] | p.degree ≤ (k : WithBot ℕ)}) :=
  rfl

/-- Any polynomial of degree at most $k$ upper bounds `acfInertiaBound G k`. -/
theorem acfInertiaBound_le_polyInertiaBound [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {p : ℝ[X]} (hp : p.degree ≤ (k : WithBot ℕ)) :
    acfInertiaBound G k ≤ polyInertiaBound G p :=
  Nat.sInf_le ⟨p, hp, rfl⟩

/-- `acfInertiaBound G k` is attained by some polynomial $p$ of degree at most $k$. -/
theorem exists_poly_degree_le_polyInertiaBound_eq [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    ∃ p : ℝ[X], p.degree ≤ (k : WithBot ℕ) ∧ polyInertiaBound G p = acfInertiaBound G k := by
  have hne : ((polyInertiaBound G) '' {p : ℝ[X] | p.degree ≤ (k : WithBot ℕ)}).Nonempty :=
    ⟨polyInertiaBound G 0, 0, by simp, rfl⟩
  exact Nat.sInf_mem hne

/-- Feasibility predicate for the Abiad--Coutinho--Fiol ratio bound:
$p \in \mathbb{R}_k[x]$ satisfies $p(\lambda_1(A_G)) > \lambda(p)$. -/
def IsRatioFeasiblePoly [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (p : ℝ[X]) : Prop :=
  p.degree ≤ (k : WithBot ℕ) ∧
    polyEigRestMin G p < WithTop.some (p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩))

/-- Definitional expansion of `IsRatioFeasiblePoly`. -/
theorem isRatioFeasiblePoly_def [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (p : ℝ[X]) :
    IsRatioFeasiblePoly G k p =
      (p.degree ≤ (k : WithBot ℕ) ∧
        polyEigRestMin G p < WithTop.some (p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩))) :=
  rfl

/-- Characterization of `IsRatioFeasiblePoly` in terms of a finite real value `l` for
`polyEigRestMin G p`. -/
@[simp, grind =]
theorem isRatioFeasiblePoly_iff [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {p : ℝ[X]} :
    IsRatioFeasiblePoly G k p ↔
      p.degree ≤ (k : WithBot ℕ) ∧
        ∃ l : ℝ, polyEigRestMin G p = (l : WithTop ℝ) ∧
          l < p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩) := by
  rw [isRatioFeasiblePoly_def]
  constructor
  · rintro ⟨hp, hlt⟩
    refine ⟨hp, ?_⟩
    cases hlam : polyEigRestMin G p with
    | top =>
      rw [hlam] at hlt
      exact absurd hlt not_top_lt
    | coe l =>
      rw [hlam, WithTop.coe_lt_coe] at hlt
      exact ⟨l, rfl, hlt⟩
  · rintro ⟨hp, l, hlam, hlt⟩
    refine ⟨hp, ?_⟩
    rw [hlam, WithTop.coe_lt_coe]
    exact hlt

/-- For a polynomial $p$ and real number $l$, the ratio quantity
$n \cdot \frac{W(p) - l}{p(\lambda_1(A_G)) - l}$, packaged in `WithTop ℝ` as
`polyRatioBound G p` (equal to `⊤` when `polyEigRestMin G p` is `⊤` or $\ge p(\lambda_1(A_G))$). -/
noncomputable def polyRatioBound [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ[X]) : WithTop ℝ :=
  match polyEigRestMin G p with
  | ⊤ => ⊤
  | (l : ℝ) =>
    if l < p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩) then
      (((Fintype.card V : ℝ) * (polyDiagMax G p - l) /
        (p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩) - l) : ℝ) : WithTop ℝ)
    else ⊤

/-- Definitional expansion of `polyRatioBound`. -/
theorem polyRatioBound_def [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) :
    polyRatioBound G p =
      match polyEigRestMin G p with
      | ⊤ => ⊤
      | (l : ℝ) =>
        if l < p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩) then
          (((Fintype.card V : ℝ) * (polyDiagMax G p - l) /
            (p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩) - l) : ℝ) : WithTop ℝ)
        else ⊤ :=
  rfl

/-- Explicit real-number formula for `polyRatioBound G p` when
`polyEigRestMin G p = (l : WithTop ℝ)` with
`l < p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩)`. -/
theorem polyRatioBound_eq_coe [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : ℝ[X]} {l : ℝ} (hlam : polyEigRestMin G p = (l : WithTop ℝ))
    (hlt : l < p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩)) :
    polyRatioBound G p =
      (((Fintype.card V : ℝ) * (polyDiagMax G p - l) /
        (p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩) - l) : ℝ) : WithTop ℝ) := by
  rw [polyRatioBound_def, hlam]
  dsimp only
  split_ifs
  rfl

/-- The Abiad--Coutinho--Fiol ratio bound $\mathcal{R}_k(G)$, defined as the infimum of
$\mathcal{R}^p_k(G)$ over all $p \in \mathbb{R}_k[x]$ with $p(\lambda_1(A_G)) > \lambda(p)$
(taking value `⊤` in `WithTop ℝ` when no such polynomial exists). -/
noncomputable def acfRatioBound [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : WithTop ℝ :=
  @ite (WithTop ℝ) (∃ p : ℝ[X], IsRatioFeasiblePoly G k p) (Classical.propDecidable _)
    ((sInf {r : ℝ | ∃ p : ℝ[X], IsRatioFeasiblePoly G k p ∧
        polyRatioBound G p = (r : WithTop ℝ)} : ℝ) : WithTop ℝ)
    ⊤

/-- Definitional expansion of `acfRatioBound`. -/
theorem acfRatioBound_def [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    acfRatioBound G k =
      @ite (WithTop ℝ) (∃ p : ℝ[X], IsRatioFeasiblePoly G k p) (Classical.propDecidable _)
        ((sInf {r : ℝ | ∃ p : ℝ[X], IsRatioFeasiblePoly G k p ∧
            polyRatioBound G p = (r : WithTop ℝ)} : ℝ) : WithTop ℝ)
        ⊤ :=
  rfl

/-- Every feasible polynomial yields a strictly positive real `polyRatioBound G p`. -/
theorem polyRatioBound_pos_of_feasible [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {p : ℝ[X]} (hp : IsRatioFeasiblePoly G k p) :
    ∃ r : ℝ, 0 < r ∧ polyRatioBound G p = (r : WithTop ℝ) := by
  obtain ⟨_, l, hlam, hlt⟩ := isRatioFeasiblePoly_iff.mp hp
  have htr :
      ∑ u : V, (Polynomial.aeval (G.adjMatrix ℝ) p) u u =
        ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) := by
    have hA : (G.adjMatrix ℝ).IsHermitian := G.isHermitian_adjMatrix_real
    have htr1 : (Polynomial.aeval (G.adjMatrix ℝ) p).trace =
        ∑ u : V, (Polynomial.aeval (G.adjMatrix ℝ) p) u u := rfl
    have htr2 : (Polynomial.aeval (G.adjMatrix ℝ) p).trace =
        ∑ u : V, p.eval (hA.eigenvalues u) := by
      rw [Matrix.IsHermitian.aeval_eq_conj_diagonal hA p,
        Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      have hunit : (hA.eigenvectorUnitary : Matrix V V ℝ)ᴴ *
          (hA.eigenvectorUnitary : Matrix V V ℝ) = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
      rw [hunit, Matrix.one_mul]
      simp [Matrix.trace, Matrix.diag_apply]
    have hsum_eq : ∑ u : V, p.eval (hA.eigenvalues u) =
        ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) := by
      let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
      exact (Fintype.sum_equiv e (fun i ↦ p.eval (G.adjEigenvalues i))
        (fun u ↦ p.eval (hA.eigenvalues u)) fun i ↦ by
          simp [SimpleGraph.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, e]).symm
    exact htr1.symm.trans (htr2.trans hsum_eq)
  have hcard_ge2 : 2 ≤ Fintype.card V := by
    by_contra! hle1
    have htop := polyEigRestMin_eq_top_of_card_le_one G (Nat.lt_succ_iff.mp hle1) p
    rw [htop] at hlam
    exact WithTop.top_ne_coe hlam
  have hle_diag : ∑ u : V, (Polynomial.aeval (G.adjMatrix ℝ) p) u u ≤
      (Fintype.card V : ℝ) * polyDiagMax G p := by
    calc ∑ u : V, (Polynomial.aeval (G.adjMatrix ℝ) p) u u
        ≤ ∑ _u : V, polyDiagMax G p :=
          Finset.sum_le_sum fun u _ ↦ aeval_adjMatrix_diag_le_polyDiagMax G p u
      _ = (Fintype.card V : ℝ) * polyDiagMax G p := by simp
  have hlt_eig : (Fintype.card V : ℝ) * l <
      ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) := by
    have hrest_ge : ((Fintype.card V - 1 : ℕ) : ℝ) * l ≤
        ∑ i : Fin (Fintype.card V - 1),
          p.eval (G.adjEigenvalues (Fin.cast (Nat.sub_add_cancel Fintype.card_pos) i.succ)) := by
      calc ((Fintype.card V - 1 : ℕ) : ℝ) * l
          = ∑ _i : Fin (Fintype.card V - 1), l := by simp
        _ ≤ ∑ i : Fin (Fintype.card V - 1),
              p.eval (G.adjEigenvalues
                (Fin.cast (Nat.sub_add_cancel Fintype.card_pos) i.succ)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hle_wt := polyEigRestMin_le_eval G p
              (i := Fin.cast (Nat.sub_add_cancel Fintype.card_pos) i.succ) (by simp)
            rw [hlam, WithTop.coe_le_coe] at hle_wt
            exact hle_wt
    have hsum_cast :
        ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) =
          p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩) +
            ∑ i : Fin (Fintype.card V - 1),
              p.eval (G.adjEigenvalues
                (Fin.cast (Nat.sub_add_cancel Fintype.card_pos) i.succ)) := by
      let e : Fin (Fintype.card V - 1 + 1) ≃ Fin (Fintype.card V) :=
        finCongr (Nat.sub_add_cancel Fintype.card_pos)
      rw [← Equiv.sum_comp e (fun i ↦ p.eval (G.adjEigenvalues i)), Fin.sum_univ_succ]
      rfl
    have hcard_split : (Fintype.card V : ℝ) * l =
        l + ((Fintype.card V - 1 : ℕ) : ℝ) * l := by
      have h1 : (Fintype.card V : ℝ) = 1 + ((Fintype.card V - 1 : ℕ) : ℝ) := by
        have := Fintype.card_pos (α := V)
        norm_cast
        omega
      rw [h1, add_mul, one_mul]
    rw [hsum_cast]
    linarith
  have hW_gt : l < polyDiagMax G p := by
    have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    nlinarith
  have hden_pos : 0 < p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩) - l := sub_pos.mpr hlt
  have hnum_pos : 0 < (Fintype.card V : ℝ) * (polyDiagMax G p - l) :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (sub_pos.mpr hW_gt)
  refine ⟨(Fintype.card V : ℝ) * (polyDiagMax G p - l) /
      (p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩) - l),
    div_pos hnum_pos hden_pos, polyRatioBound_eq_coe G hlam hlt⟩

/-- Lower-bound witness for the feasible ratio set: every value is positive. -/
theorem bddBelow_polyRatioBound_set [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    BddBelow {r : ℝ | ∃ p : ℝ[X], IsRatioFeasiblePoly G k p ∧
      polyRatioBound G p = (r : WithTop ℝ)} := by
  refine ⟨0, ?_⟩
  rintro r ⟨p, hp, hr⟩
  obtain ⟨r', hr'_pos, hr'⟩ := polyRatioBound_pos_of_feasible G hp
  have heq : r' = r := WithTop.coe_injective (hr'.symm.trans hr)
  exact heq ▸ hr'_pos.le

/-- Any feasible polynomial $p \in \mathbb{R}_k[x]$ upper bounds `acfRatioBound G k`. -/
theorem acfRatioBound_le_polyRatioBound [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {p : ℝ[X]} (hp : IsRatioFeasiblePoly G k p) :
    acfRatioBound G k ≤ polyRatioBound G p := by
  rw [acfRatioBound_def]
  split_ifs with hne
  · obtain ⟨r, _, hr⟩ := polyRatioBound_pos_of_feasible G hp
    rw [hr, WithTop.coe_le_coe]
    exact csInf_le (bddBelow_polyRatioBound_set G k) ⟨p, hp, hr⟩
  · exact False.elim (hne ⟨p, hp⟩)

/-- Lower bound characterization for `acfRatioBound G k` against a real constant `c`:
`(c : WithTop ℝ) ≤ acfRatioBound G k` iff `c` is at most `r` for every feasible `p` with
`polyRatioBound G p = r`. -/
theorem coe_le_acfRatioBound_iff [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (c : ℝ) :
    (c : WithTop ℝ) ≤ acfRatioBound G k ↔
      ∀ p : ℝ[X], IsRatioFeasiblePoly G k p → (c : WithTop ℝ) ≤ polyRatioBound G p := by
  rw [acfRatioBound_def]
  split_ifs with hne
  · constructor
    · intro h p hp
      obtain ⟨r, _, hr⟩ := polyRatioBound_pos_of_feasible G hp
      rw [hr]
      exact h.trans (WithTop.coe_le_coe.mpr
        (csInf_le (bddBelow_polyRatioBound_set G k) ⟨p, hp, hr⟩))
    · intro h
      rw [WithTop.coe_le_coe]
      obtain ⟨p₀, hp₀⟩ := hne
      obtain ⟨r₀, _, hr₀⟩ := polyRatioBound_pos_of_feasible G hp₀
      refine le_csInf ⟨r₀, p₀, hp₀, hr₀⟩ ?_
      rintro r ⟨p, hp, hr⟩
      have hc := h p hp
      rwa [hr, WithTop.coe_le_coe] at hc
  · simp only [le_top, true_iff]
    intro p hp
    exact False.elim (hne ⟨p, hp⟩)

end ACFParameters

/-! ### 2. Lovász Matrix Sets and Weighted Inertia Parameters -/

section LovaszAndWeighted

variable {V : Type*}

/-- The Lovász matrix set $\mathcal{L}_G$: symmetric real matrices $X$ with $X_{i,j} = 1$
whenever $i = j$ or $i, j$ are non-adjacent in $G$. -/
def lovaszThetaMatSet (G : SimpleGraph V) : Set (Matrix V V ℝ) :=
  {X : Matrix V V ℝ | X.IsSymm ∧ ∀ i j : V, (i = j ∨ ¬ G.Adj i j) → X i j = 1}

/-- Definitional expansion of `lovaszThetaMatSet`. -/
theorem lovaszThetaMatSet_def (G : SimpleGraph V) :
    lovaszThetaMatSet G =
      {X : Matrix V V ℝ | X.IsSymm ∧ ∀ i j : V, (i = j ∨ ¬ G.Adj i j) → X i j = 1} :=
  rfl

/-- Membership characterization for `lovaszThetaMatSet`. -/
@[simp, grind =]
theorem mem_lovaszThetaMatSet_iff {G : SimpleGraph V} {X : Matrix V V ℝ} :
    X ∈ lovaszThetaMatSet G ↔
      X.IsSymm ∧ ∀ i j : V, (i = j ∨ ¬ G.Adj i j) → X i j = 1 :=
  Iff.rfl

/-- The relaxed Lovász matrix set $\mathcal{L}^*_G$: symmetric real matrices $X$ with
$X_{i,j} = 1$ for distinct non-adjacent $i, j$ and $X_{i,i} \ge 1$ for all $i$. -/
def lovaszThetaStarMatSet (G : SimpleGraph V) : Set (Matrix V V ℝ) :=
  {X : Matrix V V ℝ | X.IsSymm ∧
    (∀ i j : V, i ≠ j → ¬ G.Adj i j → X i j = 1) ∧ (∀ i : V, 1 ≤ X i i)}

/-- Definitional expansion of `lovaszThetaStarMatSet`. -/
theorem lovaszThetaStarMatSet_def (G : SimpleGraph V) :
    lovaszThetaStarMatSet G =
      {X : Matrix V V ℝ | X.IsSymm ∧
        (∀ i j : V, i ≠ j → ¬ G.Adj i j → X i j = 1) ∧ (∀ i : V, 1 ≤ X i i)} :=
  rfl

/-- Membership characterization for `lovaszThetaStarMatSet`. -/
@[simp, grind =]
theorem mem_lovaszThetaStarMatSet_iff {G : SimpleGraph V} {X : Matrix V V ℝ} :
    X ∈ lovaszThetaStarMatSet G ↔
      X.IsSymm ∧ (∀ i j : V, i ≠ j → ¬ G.Adj i j → X i j = 1) ∧ (∀ i : V, 1 ≤ X i i) :=
  Iff.rfl

/-- Every matrix in $\mathcal{L}_G$ also belongs to $\mathcal{L}^*_G$. -/
theorem lovaszThetaMatSet_subset_lovaszThetaStarMatSet (G : SimpleGraph V) :
    lovaszThetaMatSet G ⊆ lovaszThetaStarMatSet G := by
  rintro X ⟨hX, h1⟩
  exact ⟨hX, fun i j _ hna ↦ h1 i j (Or.inr hna), fun i ↦ le_of_eq (h1 i i (Or.inl rfl)).symm⟩

/-- Same-size descending eigenvalue interlacing: for two Hermitian matrices
$X, Y \in M_V(\mathbb{R})$,
$\lambda_1(X) \ge \lambda_1(Y) \ge \lambda_2(X) \ge \lambda_2(Y) \ge \dots \ge \lambda_n(X) \ge
\lambda_n(Y)$. -/
def InterlacesDesc [Fintype V] [DecidableEq V] {X Y : Matrix V V ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) : Prop :=
  (∀ i : Fin (Fintype.card V), hY.eigenvalues₀ i ≤ hX.eigenvalues₀ i) ∧
    ∀ i : Fin (Fintype.card V), (h : i.val + 1 < Fintype.card V) →
      hX.eigenvalues₀ ⟨i.val + 1, h⟩ ≤ hY.eigenvalues₀ i

/-- Definitional expansion of `InterlacesDesc`. -/
theorem interlacesDesc_def [Fintype V] [DecidableEq V] {X Y : Matrix V V ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    InterlacesDesc hX hY =
      ((∀ i : Fin (Fintype.card V), hY.eigenvalues₀ i ≤ hX.eigenvalues₀ i) ∧
        ∀ i : Fin (Fintype.card V), (h : i.val + 1 < Fintype.card V) →
          hX.eigenvalues₀ ⟨i.val + 1, h⟩ ≤ hY.eigenvalues₀ i) :=
  rfl

/-- Characterization of `InterlacesDesc`. -/
@[simp, grind =]
theorem interlacesDesc_iff [Fintype V] [DecidableEq V] {X Y : Matrix V V ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    InterlacesDesc hX hY ↔
      (∀ i : Fin (Fintype.card V), hY.eigenvalues₀ i ≤ hX.eigenvalues₀ i) ∧
        ∀ i : Fin (Fintype.card V), (h : i.val + 1 < Fintype.card V) →
          hX.eigenvalues₀ ⟨i.val + 1, h⟩ ≤ hY.eigenvalues₀ i :=
  Iff.rfl

/-- The Calderbank--Frankl weighted inertia bound
$n_{\ge 0}(G) := \min_{X \in \mathcal{H}_G} |\{i \in [n] \mid \lambda_i(X) \ge 0\}|$. -/
noncomputable def weightedInertiaBound [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ (X : Matrix V V ℝ) (hX : X ∈ G.weightedAdjSet),
    k = #{i : Fin (Fintype.card V) | 0 ≤ hX.1.isHermitian.eigenvalues₀ i}}

/-- Definitional expansion of `weightedInertiaBound`. -/
theorem weightedInertiaBound_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    weightedInertiaBound G =
      sInf {k : ℕ | ∃ (X : Matrix V V ℝ) (hX : X ∈ G.weightedAdjSet),
        k = #{i : Fin (Fintype.card V) | 0 ≤ hX.1.isHermitian.eigenvalues₀ i}} :=
  rfl

/-- Every weighted adjacency matrix $X \in \mathcal{H}_G$ gives an upper bound on
`weightedInertiaBound G`. -/
theorem weightedInertiaBound_le_card_nonneg [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {X : Matrix V V ℝ} (hX : X ∈ G.weightedAdjSet) :
    weightedInertiaBound G ≤ #{i : Fin (Fintype.card V) | 0 ≤ hX.1.isHermitian.eigenvalues₀ i} :=
  Nat.sInf_le ⟨X, hX, rfl⟩

/-- `weightedInertiaBound G` is attained by some matrix $X \in \mathcal{H}_G$. -/
theorem exists_mem_weightedAdjSet_card_eq_weightedInertiaBound [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∃ (X : Matrix V V ℝ) (hX : X ∈ G.weightedAdjSet),
      #{i : Fin (Fintype.card V) | 0 ≤ hX.1.isHermitian.eigenvalues₀ i} =
        weightedInertiaBound G := by
  have hne : {k : ℕ | ∃ (X : Matrix V V ℝ) (hX : X ∈ G.weightedAdjSet),
      k = #{i : Fin (Fintype.card V) | 0 ≤ hX.1.isHermitian.eigenvalues₀ i}}.Nonempty :=
    ⟨_, 0, G.zero_mem_weightedAdjSet, rfl⟩
  obtain ⟨X, hX, hk⟩ := Nat.sInf_mem hne
  exact ⟨X, hX, hk.symm⟩

/-- The diagonal-shifted inertia score
$f(X, t) := |\{i \in [n] \mid \lambda_i(X) \ge t\}| + |\{j \in V \mid X_{j,j} < t\}|$. -/
noncomputable def shiftInertiaScore [Fintype V] [DecidableEq V] {X : Matrix V V ℝ}
    (hX : X.IsHermitian) (t : ℝ) : ℕ :=
  #{i : Fin (Fintype.card V) | t ≤ hX.eigenvalues₀ i} + #{j : V | X j j < t}

/-- Definitional expansion of `shiftInertiaScore`. -/
theorem shiftInertiaScore_def [Fintype V] [DecidableEq V] {X : Matrix V V ℝ}
    (hX : X.IsHermitian) (t : ℝ) :
    shiftInertiaScore hX t =
      #{i : Fin (Fintype.card V) | t ≤ hX.eigenvalues₀ i} + #{j : V | X j j < t} :=
  rfl

/-- `shiftInertiaScore` does not depend on the proof of Hermiticity. -/
theorem shiftInertiaScore_congr [Fintype V] [DecidableEq V] {X Y : Matrix V V ℝ}
    (h : X = Y) (hX : X.IsHermitian) (hY : Y.IsHermitian) (t : ℝ) :
    shiftInertiaScore hX t = shiftInertiaScore hY t := by
  subst h; rfl

/-- The relaxed weighted adjacency matrix set $\mathcal{H}^*_G$: symmetric real matrices $X$ with
$X_{i,j} = 0$ for all distinct non-adjacent $i, j$ in $G$ (allowing arbitrary diagonal entries). -/
def weightedAdjStarMatSet (G : SimpleGraph V) : Set (Matrix V V ℝ) :=
  {X : Matrix V V ℝ | X.IsSymm ∧ ∀ i j : V, i ≠ j → ¬ G.Adj i j → X i j = 0}

/-- Definitional expansion of `weightedAdjStarMatSet`. -/
theorem weightedAdjStarMatSet_def (G : SimpleGraph V) :
    weightedAdjStarMatSet G =
      {X : Matrix V V ℝ | X.IsSymm ∧ ∀ i j : V, i ≠ j → ¬ G.Adj i j → X i j = 0} :=
  rfl

/-- Membership characterization for `weightedAdjStarMatSet`. -/
@[simp, grind =]
theorem mem_weightedAdjStarMatSet_iff {G : SimpleGraph V} {X : Matrix V V ℝ} :
    X ∈ weightedAdjStarMatSet G ↔
      X.IsSymm ∧ ∀ i j : V, i ≠ j → ¬ G.Adj i j → X i j = 0 :=
  Iff.rfl

/-- Every matrix in $\mathcal{H}_G$ belongs to $\mathcal{H}^*_G$. -/
theorem weightedAdjSet_subset_weightedAdjStarMatSet (G : SimpleGraph V) :
    G.weightedAdjSet ⊆ weightedAdjStarMatSet G :=
  fun _ hX ↦ ⟨hX.1, hX.2.2⟩

/-- The zero matrix belongs to $\mathcal{H}^*_G$. -/
theorem zero_mem_weightedAdjStarMatSet (G : SimpleGraph V) :
    (0 : Matrix V V ℝ) ∈ weightedAdjStarMatSet G :=
  ⟨Matrix.isSymm_zero, fun _ _ _ _ ↦ rfl⟩

/-- The relaxed weighted inertia bound
$n^*_{\ge 0}(G) := \min_{X \in \mathcal{H}^*_G,\ t \in \mathbb{R}} f(X, t)$. -/
noncomputable def weightedInertiaStarBound [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ (X : Matrix V V ℝ) (hX : X ∈ weightedAdjStarMatSet G) (t : ℝ),
    k = shiftInertiaScore hX.1.isHermitian t}

/-- Definitional expansion of `weightedInertiaStarBound`. -/
theorem weightedInertiaStarBound_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    weightedInertiaStarBound G =
      sInf {k : ℕ | ∃ (X : Matrix V V ℝ) (hX : X ∈ weightedAdjStarMatSet G) (t : ℝ),
        k = shiftInertiaScore hX.1.isHermitian t} :=
  rfl

/-- Every pair $(X, t)$ with $X \in \mathcal{H}^*_G$ gives an upper bound on
`weightedInertiaStarBound G`. -/
theorem weightedInertiaStarBound_le_shiftInertiaScore [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X : Matrix V V ℝ} (hX : X ∈ weightedAdjStarMatSet G) (t : ℝ) :
    weightedInertiaStarBound G ≤ shiftInertiaScore hX.1.isHermitian t :=
  Nat.sInf_le ⟨X, hX, t, rfl⟩

/-- `weightedInertiaStarBound G` is attained by some $X \in \mathcal{H}^*_G$ and
$t \in \mathbb{R}$. -/
theorem exists_mem_weightedAdjStarMatSet_shiftInertiaScore_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∃ (X : Matrix V V ℝ) (hX : X ∈ weightedAdjStarMatSet G) (t : ℝ),
      shiftInertiaScore hX.1.isHermitian t = weightedInertiaStarBound G := by
  have hne : {k : ℕ | ∃ (X : Matrix V V ℝ) (hX : X ∈ weightedAdjStarMatSet G) (t : ℝ),
      k = shiftInertiaScore hX.1.isHermitian t}.Nonempty :=
    ⟨_, 0, zero_mem_weightedAdjStarMatSet G, 0, rfl⟩
  obtain ⟨X, hX, t, hk⟩ := Nat.sInf_mem hne
  exact ⟨X, hX, t, hk.symm⟩

end LovaszAndWeighted

end Papers.arxiv_2606_01761
