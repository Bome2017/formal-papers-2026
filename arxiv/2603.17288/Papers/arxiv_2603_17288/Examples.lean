module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Duff, Kisun Lee, "Certifying
   Galois/monodromy Actions via Homotopy Graphs", arXiv:2603.17288,
   https://arxiv.org/abs/2603.17288v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17288.HomotopyGraph
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Certified Galois/Monodromy Applications and Benchmark Systems

This module formalizes the mathematical systems, symmetry structures, Galois width properties,
and homotopy graphs from Section 4 of Duff and Lee
(`arXiv:2603.17288`):

- **Section 4.1** (`lines 688–716`): generic, even-degree, even-degree squared-coefficient, and
  palindromic univariate polynomial families and their root-pairing involutions ($x \mapsto -x$
  and $x \mapsto x^{-1}$).
- **Section 4.2**: Elkies' degree-$23$ Belyi polynomial for the
  Mathieu group $M_{23}$, the degree-$4$ defining polynomial for $g$, the $5$-vertex bowtie
  homotopy graph, and the maximal-subgroup Galois width bound.
- **Section 4.3**: the $S_4$-invariant
  cubic surface basis $(m_3, m_{21}, m_{111})$, the incidence equations for lines on $V(f)$, and
  the Klein-four ($S_2 \times S_2$) orbit decomposition $27 = 3\cdot 4 + 6\cdot 2 + 3\cdot 1$.
- **Section 4.4**: the Euclidean distance degree system for
  $f(x_1, x_2, x_3) = x_3^4 - (x_1^2 + x_2^2)^3 = 0$ and its rotational covariance.
- **Section 4.5**: the P3P Grunert system, a
  compiling counterexample to the central sign symmetry $(d_1, d_2, d_3) \mapsto (-d_1, -d_2, -d_3)$
  for the equation as printed in `\label{eq:grunert}`, and the repaired classical Grunert system
  restoring $(d_1, d_2, d_3) \mapsto (-d_1, -d_2, -d_3)$.
- **Section 4.6**: epipolar elimination
  of translation $t$ into $3 \times 3$ cross-product determinants and Cayley's rational
  parametrization $R(x, y, z) \in SO(3, \mathbb{C})$.

## Formalization Notes

- Equation `\label{eq:grunert}` (`certified-galois.tex`, line 848) prints
  $d_i^2 - 2 u_{ij} d_j + d_j^2 = D_{ij}$ with a missing factor of $d_i$ in the middle term
  (classical Grunert equation: $d_i^2 - 2 u_{ij} d_i d_j + d_j^2 = D_{ij}$). As printed, the
  central sign map $(d_1, d_2, d_3) \mapsto (-d_1, -d_2, -d_3)$ (`line 860`) is not a symmetry
  (`grunert_source_sign_symmetry_counterexample`), whereas the repaired equation satisfies it
  identically (`grunertRepaired_neg_symmetry`).
-/

@[expose] public section

namespace Papers.arxiv_2603_17288

open TauCeti
open scoped Matrix

/-! ### Section 4.1: Univariate polynomial families (`lines 688–716`) -/

/-- Generic univariate polynomial $\sum_{i=0}^d c_i x^i$ (`line 691`). -/
def univariateGenericPoly {d : ℕ} (c : Fin (d + 1) → ℂ) (x : ℂ) : ℂ :=
  ∑ i : Fin (d + 1), c i * x ^ (i : ℕ)

/-- Even-degree univariate family $\sum_{i=0}^d c_{2i} x^{2i}$ (`line 692`). -/
def univariateEvenPoly {d : ℕ} (c : Fin (d + 1) → ℂ) (x : ℂ) : ℂ :=
  ∑ i : Fin (d + 1), c i * x ^ (2 * (i : ℕ))

theorem univariateEvenPoly_neg {d : ℕ} (c : Fin (d + 1) → ℂ) (x : ℂ) :
    univariateEvenPoly c (-x) = univariateEvenPoly c x := by
  simp only [univariateEvenPoly, pow_mul, neg_sq]

/-- Even-degree squared-coefficient family $\sum_{i=0}^d (c_{2i} x^i)^2$ (`line 693`). -/
def univariateEvenSquaredPoly {d : ℕ} (c : Fin (d + 1) → ℂ) (x : ℂ) : ℂ :=
  ∑ i : Fin (d + 1), (c i * x ^ (i : ℕ)) ^ 2

theorem univariateEvenSquaredPoly_eq_even {d : ℕ} (c : Fin (d + 1) → ℂ) (x : ℂ) :
    univariateEvenSquaredPoly c x = univariateEvenPoly (fun i => (c i) ^ 2) x := by
  simp only [univariateEvenSquaredPoly, univariateEvenPoly]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, ← pow_mul, mul_comm (i : ℕ) 2]

theorem univariateEvenSquaredPoly_neg {d : ℕ} (c : Fin (d + 1) → ℂ) (x : ℂ) :
    univariateEvenSquaredPoly c (-x) = univariateEvenSquaredPoly c x := by
  rw [univariateEvenSquaredPoly_eq_even, univariateEvenPoly_neg,
    ← univariateEvenSquaredPoly_eq_even]

/-- Palindromic coefficient condition $c_i = c_{d-i}$ (`line 694`). -/
def IsPalindromicCoeff {d : ℕ} (c : Fin (d + 1) → ℂ) : Prop :=
  ∀ i : Fin (d + 1), c i.rev = c i

/-- Reciprocal root symmetry $x^d P(x^{-1}) = P(x)$ for any palindromic polynomial (`line 694`). -/
theorem univariateGenericPoly_palindromic_inv {d : ℕ} {c : Fin (d + 1) → ℂ}
    (hc : IsPalindromicCoeff c) {x : ℂ} (hx : x ≠ 0) :
    x ^ d * univariateGenericPoly c x⁻¹ = univariateGenericPoly c x := by
  simp only [univariateGenericPoly, Finset.mul_sum]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrev_val : (i.rev : ℕ) = d - (i : ℕ) := by
    have h := Fin.val_rev i
    omega
  have hle : (i : ℕ) ≤ d := Nat.le_of_lt_succ i.2
  rw [Fin.revPerm_apply, hc i, hrev_val, inv_pow]
  calc
    x ^ d * (c i * (x ^ (d - (i : ℕ)))⁻¹)
        = c i * (x ^ d * (x ^ (d - (i : ℕ)))⁻¹) := by ring
    _ = c i * x ^ (d - (d - (i : ℕ))) := by
        rw [← pow_sub₀ x hx (Nat.sub_le d (i : ℕ))]
    _ = c i * x ^ (i : ℕ) := by
        rw [Nat.sub_sub_self hle]

/-! ### Section 4.2: Elkies' degree-23 Belyi polynomial for $M_{23}$ -/

/-- Minimal polynomial $g^4 + g^3 + 9g^2 - 10g + 8$ defining the algebraic parameter $g$
(`\label{eq:g-poly}`, line 771). -/
def elkiesMinimalPoly (g : ℂ) : ℂ :=
  g ^ 4 + g ^ 3 + 9 * g ^ 2 - 10 * g + 8

/-- Center of the interval $G$ in `\label{eq:g-interval}` (`line 765`). -/
noncomputable def elkiesGIntervalCenter : ℂ :=
  (549472304541888876273331 : ℝ) / (10 : ℝ) ^ 24 +
    Complex.I * ((67565033576789561392800491 : ℝ) / (10 : ℝ) ^ 26)

/-- Radius $r = 10^{-30}$ of the interval $G$ in `\label{eq:g-interval}` (`line 767`). -/
noncomputable def elkiesGIntervalRadius : ℝ := (10 : ℝ) ^ (-30 : ℤ)

/-- Normalization scalar $\tau(G)$ in `\label{eq:mathieu-polynomials}` (`line 752`). -/
noncomputable def elkiesTau (G : ℂ) : ℂ :=
  ((2 : ℂ) ^ 38 * (3 : ℂ) ^ 17 / (23 : ℂ) ^ 3) *
    (47323 * G ^ 3 - 1084897 * G ^ 2 + 7751 * G - 711002)

/-- Quadratic factor $f_2(x; G)$ in `\label{eq:mathieu-polynomials}` (`lines 753–754`). -/
def elkiesF2 (x G : ℂ) : ℂ :=
  (8 * G ^ 3 + 16 * G ^ 2 - 20 * G + 20) * x ^ 2 -
    (7 * G ^ 3 + 17 * G ^ 2 - 7 * G + 76) * x +
    (-13 * G ^ 3 + 25 * G ^ 2 - 107 * G + 596)

/-- Cubic factor $f_3(x; G)$ in `\label{eq:mathieu-polynomials}` (`lines 755–756`). -/
def elkiesF3 (x G : ℂ) : ℂ :=
  8 * (31 * G ^ 3 + 405 * G ^ 2 - 459 * G + 333) * x ^ 3 +
    (941 * G ^ 3 + 1303 * G ^ 2 - 1853 * G + 1772) * x +
    (85 * G ^ 3 - 385 * G ^ 2 + 395 * G - 220)

/-- Quartic factor $f_4(x; G)$ in `\label{eq:mathieu-polynomials}` (`lines 757–759`). -/
def elkiesF4 (x G : ℂ) : ℂ :=
  32 * (4 * G ^ 3 - 69 * G ^ 2 + 74 * G - 49) * x ^ 4 +
    32 * (21 * G ^ 3 + 53 * G ^ 2 - 68 * G + 58) * x ^ 3 -
    8 * (97 * G ^ 3 + 95 * G ^ 2 - 145 * G + 148) * x ^ 2 +
    8 * (41 * G ^ 3 - 89 * G ^ 2 - G + 140) * x +
    (-123 * G ^ 3 + 391 * G ^ 2 - 93 * G + 3228)

/-- Elkies' degree-$23$ Belyi polynomial $f(x; G) = \tau^{-1} f_2(x)^2 f_3(x) f_4(x)^4$
(`\label{eq:mathieu-polynomials}`, line 760). -/
noncomputable def elkiesBelyiPoly (x G : ℂ) : ℂ :=
  (elkiesTau G)⁻¹ * (elkiesF2 x G) ^ 2 * elkiesF3 x G * (elkiesF4 x G) ^ 4

/-- Directed edge endpoints of the $5$-vertex bowtie homotopy graph $\mathcal{G}$ on
$V = \{v_0, v_1, v_2, v_3, v_4\}$ encircling $z = 0$ and $z = 1$ (`\label{fig:mathieu-data}`,
lines 731–739): triangle $(v_0, v_1, v_2)$ around $z = 0$ and $(v_0, v_3, v_4)$ around $z = 1$. -/
def mathieuBowtieEndpoints (i : Fin 6) : Fin 5 × Fin 5 :=
  match i with
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (1, 2)
  | ⟨2, _⟩ => (2, 0)
  | ⟨3, _⟩ => (0, 3)
  | ⟨4, _⟩ => (3, 4)
  | ⟨5, _⟩ => (4, 0)

/-- The $5$-vertex bowtie Serre multigraph $\mathcal{G}$ from `\label{fig:mathieu-data}`
(`lines 722–740`). -/
def mathieuBowtieGraph : SerreGraph where
  V := Fin 5
  E := Fin 6 × Bool
  src e := if e.2 then (mathieuBowtieEndpoints e.1).2 else (mathieuBowtieEndpoints e.1).1
  rev e := (e.1, !e.2)
  rev_rev e := by
    rcases e with ⟨i, b⟩
    cases b <;> rfl
  rev_ne e := by
    rcases e with ⟨i, b⟩
    cases b <;> simp

/-- Subgroup recursion for Galois width: for any subgroup $H \le G$ of a finite group $G$,
$\mathrm{gw}(G) \le \max([G : H], \mathrm{gw}(H))$
(cf. [Duff 2025, Proposition 2]). -/
theorem galoisWidth_le_max_index {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    galoisWidth G ≤ max H.index (galoisWidth H) := by
  obtain ⟨cH, hcH⟩ := exists_optimal_unrefinableSubgroupChain H
  let c : SubgroupChain G :=
    { length := cH.length + 1
      subgroups := Fin.cons (⊤ : Subgroup G) (fun i => (cH.subgroups i).map H.subtype)
      top_eq := rfl
      bot_eq := by
        rw [← Fin.succ_last, Fin.cons_succ, cH.bot_eq, Subgroup.map_bot]
      antitone_step := fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · exact le_top
        · exact Subgroup.map_mono (cH.antitone_step j) }
  have hc_width : c.width ≤ max H.index cH.width := by
    simp only [SubgroupChain.width_def, chainWidth_def]
    rw [Finset.sup_le_iff]
    intro i _
    refine Fin.cases ?_ (fun j => ?_) i
    · have h0 : c.subgroups (0 : Fin (cH.length + 1)).castSucc = ⊤ := rfl
      have h1 : c.subgroups (0 : Fin (cH.length + 1)).succ = H := by
        change (cH.subgroups 0).map H.subtype = H
        rw [cH.top_eq, Subgroup.map_top, Subgroup.range_subtype]
      rw [h0, h1, Subgroup.relIndex_top_right]
      exact le_max_left _ _
    · have hj0 : c.subgroups j.succ.castSucc = (cH.subgroups j.castSucc).map H.subtype := rfl
      have hj1 : c.subgroups j.succ.succ = (cH.subgroups j.succ).map H.subtype := rfl
      rw [hj0, hj1, Subgroup.relIndex_map_map_of_injective (cH.subgroups j.succ)
        (cH.subgroups j.castSucc) (Subgroup.subtype_injective H)]
      exact (Finset.le_sup (f := fun k : Fin cH.length =>
        (cH.subgroups k.succ).relIndex (cH.subgroups k.castSucc))
        (Finset.mem_univ j)).trans (le_max_right _ _)
  obtain ⟨c', hc'⟩ := exists_unrefinable_refinement c
  rw [← hcH]
  exact (galoisWidth_le_width c').trans (hc'.trans hc_width)

/-! ### Section 4.3: 27 lines on an $S_4$-symmetric cubic surface -/

/-- Basis monomial $m_3(x) = \sum_{i=1}^4 x_i^3$ (`line 796`). -/
def symCubicM3 (x : Fin 4 → ℂ) : ℂ :=
  (x 0) ^ 3 + (x 1) ^ 3 + (x 2) ^ 3 + (x 3) ^ 3

/-- Basis monomial $m_{21}(x) = \sum_{i \ne j} x_i^2 x_j$ (`line 797`). -/
def symCubicM21 (x : Fin 4 → ℂ) : ℂ :=
  ∑ i : Fin 4, ∑ j : Fin 4, if i ≠ j then (x i) ^ 2 * x j else 0

/-- Basis monomial $m_{111}(x) = \sum_{i < j < k} x_i x_j x_k$ (`line 798`). -/
def symCubicM111 (x : Fin 4 → ℂ) : ℂ :=
  x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3

/-- General $S_4$-symmetric cubic form $f = m_3 + a_{21} m_{21} + a_{111} m_{111}$
(`line 802`). -/
def symmetricCubicForm (a₂₁ a₁₁₁ : ℂ) (x : Fin 4 → ℂ) : ℂ :=
  symCubicM3 x + a₂₁ * symCubicM21 x + a₁₁₁ * symCubicM111 x

theorem symCubicM3_perm (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℂ) :
    symCubicM3 (x ∘ σ) = symCubicM3 x := by
  have hsum : ∀ y : Fin 4 → ℂ, symCubicM3 y = ∑ i : Fin 4, (y i) ^ 3 := fun y => by
    simp [symCubicM3, Fin.sum_univ_four]
  rw [hsum, hsum]
  exact Equiv.sum_comp σ (fun i => (x i) ^ 3)

theorem symCubicM21_perm (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℂ) :
    symCubicM21 (x ∘ σ) = symCubicM21 x := by
  simp only [symCubicM21, Function.comp_apply]
  rw [← Equiv.sum_comp σ (fun i => ∑ j : Fin 4, if i ≠ j then (x i) ^ 2 * x j else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp σ (fun j => if σ i ≠ j then (x (σ i)) ^ 2 * x j else 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ne_eq, σ.injective.eq_iff]

theorem symCubicM111_perm (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℂ) :
    symCubicM111 (x ∘ σ) = symCubicM111 x := by
  have hsum : ∀ y : Fin 4 → ℂ,
      (6 : ℂ) * symCubicM111 y =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
          if i ≠ j ∧ i ≠ k ∧ j ≠ k then y i * y j * y k else 0 := fun y => by
    simp [symCubicM111, Fin.sum_univ_four]
    ring
  apply mul_left_cancel₀ (by norm_num : (6 : ℂ) ≠ 0)
  rw [hsum, hsum]
  simp only [Function.comp_apply]
  rw [← Equiv.sum_comp σ (fun i => ∑ j : Fin 4, ∑ k : Fin 4,
    if i ≠ j ∧ i ≠ k ∧ j ≠ k then x i * x j * x k else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp σ (fun j => ∑ k : Fin 4,
    if σ i ≠ j ∧ σ i ≠ k ∧ j ≠ k then x (σ i) * x j * x k else 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp σ (fun k =>
    if σ i ≠ σ j ∧ σ i ≠ k ∧ σ j ≠ k then x (σ i) * x (σ j) * x k else 0)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ne_eq, σ.injective.eq_iff]

/-- Every $S_4$-symmetric cubic form $f = m_3 + a_{21} m_{21} + a_{111} m_{111}$ is invariant
under coordinate permutations $\sigma \in S_4$ (`line 802`). -/
theorem symmetricCubicForm_perm_invariant (a₂₁ a₁₁₁ : ℂ) (σ : Equiv.Perm (Fin 4))
    (x : Fin 4 → ℂ) :
    symmetricCubicForm a₂₁ a₁₁₁ (x ∘ σ) = symmetricCubicForm a₂₁ a₁₁₁ x := by
  simp only [symmetricCubicForm, symCubicM3_perm, symCubicM21_perm, symCubicM111_perm]

/-- Incidence condition $\ell = \mathrm{span}\{u, v\} \subset V(f)$ (`line 804`): $f(su + tv) =
0$ for all $(s, t) \in \mathbb{C}^2$. -/
def lineOnSymmetricCubic (a₂₁ a₁₁₁ : ℂ) (u v : Fin 4 → ℂ) : Prop :=
  ∀ s t : ℂ, symmetricCubicForm a₂₁ a₁₁₁ (s • u + t • v) = 0

/-- Reparametrizing a spanning pair $(u, v)$ of $\ell \subset \mathbb{P}^3$ preserves the
incidence condition $\ell \subset V(f)$ (`line 804`). -/
theorem lineOnSymmetricCubic_linear_comb {a₂₁ a₁₁₁ : ℂ} {u v : Fin 4 → ℂ}
    (h : lineOnSymmetricCubic a₂₁ a₁₁₁ u v) (α β γ δ : ℂ) :
    lineOnSymmetricCubic a₂₁ a₁₁₁ (α • u + β • v) (γ • u + δ • v) := by
  intro s t
  have hvec : s • (α • u + β • v) + t • (γ • u + δ • v) =
      (s * α + t * γ) • u + (s * β + t * δ) • v := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hvec]
  exact h (s * α + t * γ) (s * β + t * δ)

/-- Index map on `{0, ..., 26}` implementing the Klein-four ($S_2 \times S_2$) permutation
action on the $27$ lines (`line 813`): $3$ orbits of size $4$ (`0..11`), $6$ orbits of size $2$
(`12..23`), and $3$ fixed points (`24..26`). -/
def kleinFour27Nat (g : Bool × Bool) (n : ℕ) : ℕ :=
  if n < 12 then
    let b := n / 4
    let r := n % 4
    let r0 := if g.1 then 1 - r % 2 else r % 2
    let r1 := if g.2 then 1 - r / 2 else r / 2
    4 * b + 2 * r1 + r0
  else if n < 24 then
    let k := (n - 12) / 2
    let r := (n - 12) % 2
    let flip := match k with
      | 0 | 1 => g.1
      | 2 | 3 => g.2
      | _ => xor g.1 g.2
    12 + 2 * k + (if flip then 1 - r else r)
  else n

theorem kleinFour27Nat_lt (g : Bool × Bool) {n : ℕ} (hn : n < 27) :
    kleinFour27Nat g n < 27 := by
  revert g
  interval_cases n <;> rintro ⟨_ | _, _ | _⟩ <;> decide

/-- The Klein-four group $V_4 = \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ acting on
the $27$ lines (`line 813`). -/
def kleinFour27Perm (g : Bool × Bool) : Equiv.Perm (Fin 27) where
  toFun i := ⟨kleinFour27Nat g i.1, kleinFour27Nat_lt g i.2⟩
  invFun i := ⟨kleinFour27Nat g i.1, kleinFour27Nat_lt g i.2⟩
  left_inv i := by
    fin_cases i <;> rcases g with ⟨_ | _, _ | _⟩ <;> decide
  right_inv i := by
    fin_cases i <;> rcases g with ⟨_ | _, _ | _⟩ <;> decide

/-- Orbit structure of the $V_4$ monodromy action on the $27$ lines (`line 813`):
$3 \cdot 4 + 6 \cdot 2 + 3 \cdot 1 = 27$, with $3$ fixed lines (`24, 25, 26`), $6$ orbits of size
$2$, and $3$ orbits of size $4$, acting faithfully. -/
theorem kleinFour27Perm_orbit_structure :
    (∀ (g : Bool × Bool) (i : Fin 27), 24 ≤ i.1 → kleinFour27Perm g i = i) ∧
    (∀ (i : Fin 27), 12 ≤ i.1 → i.1 < 24 →
      ∀ g : Bool × Bool, (kleinFour27Perm g i).1 / 2 = i.1 / 2) ∧
    (∀ (i : Fin 27), i.1 < 12 →
      ∀ g : Bool × Bool, (kleinFour27Perm g i).1 / 4 = i.1 / 4) ∧
    (∀ g₁ g₂ : Bool × Bool,
      kleinFour27Perm g₁ = kleinFour27Perm g₂ → g₁ = g₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g i hi
    rcases g with ⟨_ | _, _ | _⟩ <;> fin_cases i <;> simp at hi <;> decide
  · intro i hi1 hi2 g
    rcases g with ⟨_ | _, _ | _⟩ <;> fin_cases i <;> simp at hi1 hi2 <;> decide
  · intro i hi g
    rcases g with ⟨_ | _, _ | _⟩ <;> fin_cases i <;> simp at hi <;> decide
  · intro g₁ g₂ h
    rcases g₁ with ⟨_ | _, _ | _⟩ <;> rcases g₂ with ⟨_ | _, _ | _⟩ <;>
      first
      | rfl
      | exfalso; exact absurd (congrFun (congrArg DFunLike.coe h) 0) (by decide)

/-! ### Section 4.4: Nearest point / Euclidean distance degree -/

/-- Defining polynomial $f(x_1, x_2, x_3) = x_3^4 - (x_1^2 + x_2^2)^3$ (`line 819`). -/
def edDegreeSurface (x : Fin 3 → ℂ) : ℂ :=
  (x 2) ^ 4 - ((x 0) ^ 2 + (x 1) ^ 2) ^ 3

/-- Augmented $4 \times 4$ Euclidean distance critical-point system $F(x, \lambda; u)$
(`lines 822–823`). -/
def edDegreeSystem (u : Fin 3 → ℂ) (x : Fin 3 → ℂ) (lam : ℂ) : Fin 4 → ℂ
  | ⟨0, _⟩ => 2 * (x 0 - u 0) - 6 * x 0 * lam * ((x 0) ^ 2 + (x 1) ^ 2) ^ 2
  | ⟨1, _⟩ => 2 * (x 1 - u 1) - 6 * x 1 * lam * ((x 0) ^ 2 + (x 1) ^ 2) ^ 2
  | ⟨2, _⟩ => 2 * (x 2 - u 2) + 4 * lam * (x 2) ^ 3
  | ⟨3, _⟩ => edDegreeSurface x

/-- Rotational $SO(2, \mathbb{C})$ covariance of the Euclidean distance critical-point system
around the $x_3$-axis (`line 822`). -/
theorem edDegreeSystem_rot_invariance {c s : ℂ} (hcs : c ^ 2 + s ^ 2 = 1)
    (u x : Fin 3 → ℂ) (lam : ℂ) :
    let rot : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun v =>
      ![c * v 0 - s * v 1, s * v 0 + c * v 1, v 2]
    edDegreeSystem (rot u) (rot x) lam 3 = edDegreeSystem u x lam 3 := by
  simp only [edDegreeSystem, edDegreeSurface]
  have h0 : (![c * x 0 - s * x 1, s * x 0 + c * x 1, x 2] : Fin 3 → ℂ) 0 = c * x 0 - s * x 1 := rfl
  have h1 : (![c * x 0 - s * x 1, s * x 0 + c * x 1, x 2] : Fin 3 → ℂ) 1 = s * x 0 + c * x 1 := rfl
  have h2 : (![c * x 0 - s * x 1, s * x 0 + c * x 1, x 2] : Fin 3 → ℂ) 2 = x 2 := rfl
  rw [h0, h1, h2]
  have hsum : (c * x 0 - s * x 1) ^ 2 + (s * x 0 + c * x 1) ^ 2 =
      (c ^ 2 + s ^ 2) * ((x 0) ^ 2 + (x 1) ^ 2) := by ring
  rw [hsum, hcs, one_mul]

/-! ### Section 4.5: P3P Grunert system, source erratum, and repair -/

/-- The P3P system as printed in `\label{eq:grunert}` (`certified-galois.tex`, line 848):
$d_i^2 - 2 u_{ij} d_j + d_j^2 - D_{ij}$ for $(i, j) \in \{(1, 2), (1, 3), (2, 3)\}$
(missing the factor $d_i$ in $-2 u_{ij} d_i d_j$). -/
def grunertSourceSystem (u₁₂ u₁₃ u₂₃ D₁₂ D₁₃ D₂₃ : ℂ) (d : Fin 3 → ℂ) : Fin 3 → ℂ
  | ⟨0, _⟩ => (d 0) ^ 2 - 2 * u₁₂ * d 1 + (d 1) ^ 2 - D₁₂
  | ⟨1, _⟩ => (d 0) ^ 2 - 2 * u₁₃ * d 2 + (d 2) ^ 2 - D₁₃
  | ⟨2, _⟩ => (d 1) ^ 2 - 2 * u₂₃ * d 2 + (d 2) ^ 2 - D₂₃

/-- The repaired classical Grunert P3P system (`\label{eq:grunert}`, line 848):
$d_i^2 - 2 u_{ij} d_i d_j + d_j^2 - D_{ij} = 0$ for $1 \le i < j \le 3$. -/
def grunertRepairedSystem (u₁₂ u₁₃ u₂₃ D₁₂ D₁₃ D₂₃ : ℂ) (d : Fin 3 → ℂ) : Fin 3 → ℂ
  | ⟨0, _⟩ => (d 0) ^ 2 - 2 * u₁₂ * d 0 * d 1 + (d 1) ^ 2 - D₁₂
  | ⟨1, _⟩ => (d 0) ^ 2 - 2 * u₁₃ * d 0 * d 2 + (d 2) ^ 2 - D₁₃
  | ⟨2, _⟩ => (d 1) ^ 2 - 2 * u₂₃ * d 1 * d 2 + (d 2) ^ 2 - D₂₃

/-- **Source erratum counterexample (`certified-galois.tex`, lines 848 & 860)**:
under non-degenerate equilateral parameters $u_{12} = u_{13} = u_{23} = 1/2$ and
$D_{12} = D_{13} = D_{23} = 1$, $(d_1, d_2, d_3) = (1, 1, 1)$ solves `grunertSourceSystem`,
whereas $(-1, -1, -1)$ evaluates to $(2, 2, 2) \ne 0$, refuting the claim on line 860 that
$(d_1, d_2, d_3) \mapsto (-d_1, -d_2, -d_3)$ is a symmetry of `\label{eq:grunert}`. -/
theorem grunert_source_sign_symmetry_counterexample :
    let u : ℂ := (1 : ℂ) / 2
    let D : ℂ := 1
    let d : Fin 3 → ℂ := ![1, 1, 1]
    grunertSourceSystem u u u D D D d = 0 ∧
      grunertSourceSystem u u u D D D (-d) ≠ 0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i <;> norm_num [grunertSourceSystem]
  · intro h
    have h0 := congrFun h 0
    norm_num [grunertSourceSystem] at h0

/-- **Repaired P3P central sign symmetry (`line 860`)**: for the repaired classical Grunert
system `grunertRepairedSystem`, $(d_1, d_2, d_3) \mapsto (-d_1, -d_2, -d_3)$ is an exact
involution symmetry for all parameter values. -/
theorem grunertRepaired_neg_symmetry (u₁₂ u₁₃ u₂₃ D₁₂ D₁₃ D₂₃ : ℂ) (d : Fin 3 → ℂ) :
    grunertRepairedSystem u₁₂ u₁₃ u₂₃ D₁₂ D₁₃ D₂₃ (-d) =
      grunertRepairedSystem u₁₂ u₁₃ u₂₃ D₁₂ D₁₃ D₂₃ d := by
  ext i
  fin_cases i <;> simp only [grunertRepairedSystem, Pi.neg_apply] <;> ring

/-! ### Section 4.6: 5-point relative pose problem -/

private theorem det_fin3 (A : Matrix (Fin 3) (Fin 3) ℂ) :
    A.det = A 0 0 * A 1 1 * A 2 2 + A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 -
      A 0 2 * A 1 1 * A 2 0 - A 0 1 * A 1 0 * A 2 2 - A 0 0 * A 1 2 * A 2 1 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_three, Fin.succAbove]
  ring

/-- Cross product $u \times v$ in $\mathbb{C}^3$. -/
def crossProd3 (u v : Fin 3 → ℂ) : Fin 3 → ℂ
  | ⟨0, _⟩ => u 1 * v 2 - u 2 * v 1
  | ⟨1, _⟩ => u 2 * v 0 - u 0 * v 2
  | ⟨2, _⟩ => u 0 * v 1 - u 1 * v 0

/-- Skew-symmetric matrix $[t]_\times$ inducing the cross product with $t$ (`line 872`). -/
def skewCrossMatrix (t : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => -t 2
  | ⟨0, _⟩, ⟨2, _⟩ => t 1
  | ⟨1, _⟩, ⟨0, _⟩ => t 2
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨2, _⟩ => -t 0
  | ⟨2, _⟩, ⟨0, _⟩ => -t 1
  | ⟨2, _⟩, ⟨1, _⟩ => t 0
  | ⟨2, _⟩, ⟨2, _⟩ => 0

theorem skewCrossMatrix_mulVec (t v : Fin 3 → ℂ) :
    (skewCrossMatrix t).mulVec v = crossProd3 t v := by
  ext i
  fin_cases i <;> simp [skewCrossMatrix, crossProd3, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three] <;> ring

/-- Epipolar constraint $\tilde{y}_{2, i}^\top ([t]_\times R) \tilde{y}_{1, i} = 0$
(`\label{eq:epipolar-constraint}`, line 870). -/
def epipolarConstraint (R : Matrix (Fin 3) (Fin 3) ℂ) (t y₁ y₂ : Fin 3 → ℂ) : Prop :=
  dotProduct y₂ ((skewCrossMatrix t * R).mulVec y₁) = 0

/-- Scalar triple product identity: $\tilde{y}_2^\top ([t]_\times R) \tilde{y}_1 =
t^\top (\tilde{y}_2 \times R \tilde{y}_1)$. -/
theorem epipolarConstraint_iff_dot_cross (R : Matrix (Fin 3) (Fin 3) ℂ) (t y₁ y₂ : Fin 3 → ℂ) :
    epipolarConstraint R t y₁ y₂ ↔ dotProduct t (crossProd3 y₂ (R.mulVec y₁)) = 0 := by
  simp only [epipolarConstraint, ← Matrix.mulVec_mulVec, skewCrossMatrix_mulVec,
    dotProduct, crossProd3, Fin.sum_univ_three]
  constructor <;> intro h <;> linear_combination -h

/-- **Epipolar elimination of translation (`lines 881–894`)**: if a nonzero translation
$t \ne 0$ satisfies the epipolar constraints for five image-point pairs, then the $3 \times 3$
matrix with columns $\tilde{y}_{2,1} \times R\tilde{y}_{1,1}$,
$\tilde{y}_{2,2} \times R\tilde{y}_{1,2}$, and $\tilde{y}_{2,i} \times R\tilde{y}_{1,i}$ has
determinant zero for each $i \in \{3, 4, 5\}$. -/
theorem epipolar_det_elimination {R : Matrix (Fin 3) (Fin 3) ℂ} {t : Fin 3 → ℂ} (ht : t ≠ 0)
    {y₁ y₂ : Fin 5 → (Fin 3 → ℂ)}
    (hepi : ∀ k : Fin 5, epipolarConstraint R t (y₁ k) (y₂ k))
    (i : Fin 5) :
    let v₁ := crossProd3 (y₂ 0) (R.mulVec (y₁ 0))
    let v₂ := crossProd3 (y₂ 1) (R.mulVec (y₁ 1))
    let v₃ := crossProd3 (y₂ i) (R.mulVec (y₁ i))
    let M : Matrix (Fin 3) (Fin 3) ℂ := fun r c =>
      match c with
      | ⟨0, _⟩ => v₁ r
      | ⟨1, _⟩ => v₂ r
      | ⟨2, _⟩ => v₃ r
    M.det = 0 := by
  intro v₁ v₂ v₃ M
  have hv₁ : dotProduct t v₁ = 0 := (epipolarConstraint_iff_dot_cross R t (y₁ 0) (y₂ 0)).mp (hepi 0)
  have hv₂ : dotProduct t v₂ = 0 := (epipolarConstraint_iff_dot_cross R t (y₁ 1) (y₂ 1)).mp (hepi 1)
  have hv₃ : dotProduct t v₃ = 0 := (epipolarConstraint_iff_dot_cross R t (y₁ i) (y₂ i)).mp (hepi i)
  simp only [dotProduct, Fin.sum_univ_three] at hv₁ hv₂ hv₃
  have hdet_mul : ∀ k : Fin 3, M.det * t k = 0 := by
    intro k
    fin_cases k
    · change M.det * t 0 = 0
      rw [det_fin3]
      dsimp only [M]
      linear_combination (v₂ 1 * v₃ 2 - v₂ 2 * v₃ 1) * hv₁ +
        (v₁ 2 * v₃ 1 - v₁ 1 * v₃ 2) * hv₂ +
        (v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1) * hv₃
    · change M.det * t 1 = 0
      rw [det_fin3]
      dsimp only [M]
      linear_combination (v₂ 2 * v₃ 0 - v₂ 0 * v₃ 2) * hv₁ +
        (v₁ 0 * v₃ 2 - v₁ 2 * v₃ 0) * hv₂ +
        (v₁ 2 * v₂ 0 - v₁ 0 * v₂ 2) * hv₃
    · change M.det * t 2 = 0
      rw [det_fin3]
      dsimp only [M]
      linear_combination (v₂ 0 * v₃ 1 - v₂ 1 * v₃ 0) * hv₁ +
        (v₁ 1 * v₃ 0 - v₁ 0 * v₃ 1) * hv₂ +
        (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) * hv₃
  by_contra hdet
  apply ht
  ext k
  exact (mul_eq_zero.mp (hdet_mul k)).resolve_left hdet

/-- Cayley's rational parametrization $R(x, y, z)$ of $SO(3)$ (`lines 896–903`). -/
noncomputable def cayleyRotation (x y z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let s := (1 + x ^ 2 + y ^ 2 + z ^ 2)⁻¹
  ![![s * (x ^ 2 - y ^ 2 - z ^ 2 + 1), s * (2 * x * y - 2 * z), s * (2 * x * z + 2 * y)],
    ![s * (2 * x * y + 2 * z), s * (-x ^ 2 + y ^ 2 - z ^ 2 + 1), s * (2 * y * z - 2 * x)],
    ![s * (2 * x * z - 2 * y), s * (2 * y * z + 2 * x), s * (-x ^ 2 - y ^ 2 + z ^ 2 + 1)]]

/-- Orthogonality $R(x, y, z) R(x, y, z)^\top = I_3$ whenever $1 + x^2 + y^2 + z^2 \ne 0$
(`lines 895–903`). -/
theorem cayleyRotation_mul_transpose {x y z : ℂ} (hden : 1 + x ^ 2 + y ^ 2 + z ^ 2 ≠ 0) :
    cayleyRotation x y z * (cayleyRotation x y z)ᵀ = 1 := by
  ext i j
  change ∑ k : Fin 3, cayleyRotation x y z i k * cayleyRotation x y z j k =
    (1 : Matrix (Fin 3) (Fin 3) ℂ) i j
  fin_cases i <;> fin_cases j <;>
    simp [cayleyRotation, Fin.sum_univ_three] <;>
    field_simp [hden] <;>
    ring

/-- Special orthogonality $\det R(x, y, z) = 1$ whenever $1 + x^2 + y^2 + z^2 \ne 0$
(`lines 895–903`). -/
theorem cayleyRotation_det {x y z : ℂ} (hden : 1 + x ^ 2 + y ^ 2 + z ^ 2 ≠ 0) :
    (cayleyRotation x y z).det = 1 := by
  rw [det_fin3]
  simp [cayleyRotation]
  field_simp [hden]
  ring

end Papers.arxiv_2603_17288
