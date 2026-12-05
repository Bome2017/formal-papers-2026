module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Valencia-Negrete, J. Flores, M. Perez,
   M. Romero de Terreros, M. Favela, "A Differential Algebraic Framework for Boundary Layer
   $α$-Models", arXiv:2609.16442, https://arxiv.org/abs/2609.16442v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: C. Valencia-Negrete, J. Flores, M. Perez,
M. Romero de Terreros, and M. Favela, "A Differential Algebraic Framework for Boundary Layer
alpha-Models", arXiv:2609.16442 (v1), https://arxiv.org/abs/2609.16442v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2609_16442/README.md.
-/

public import Papers.arxiv_2609_16442.LinearJetElimination

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Triangular Order-Zero Linear Differential Elimination

This module develops canonical recursive back-substitution (`triangularElimG`, `triangularElimA`,
`triangularElimUpTo`) for triangular order-zero linear differential systems
$C(c_m) X_{\mathrm{idx}(m), 0} - G_m$ ($c_m$ a unit) inside `MvPolynomial (ι × ℕ) R`, building on
`Papers.arxiv_2609_16442.LinearJetElimination`. It establishes leader, degree, initial, and
separant formulas, autoreducedness, differential ideal equivalence, unique parametric solution
extension, coherent normal-form membership (`Q ∈ [Σ] ↔ Q = 0` for purely parametric `Q`), and
concrete `ℚ` benchmarks under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_16442.triangularElimG`, `Papers.arxiv_2609_16442.triangularElimA`,
  `Papers.arxiv_2609_16442.triangularElimUpTo`: recursive back-substitution right-hand sides,
  eliminated polynomials, and stage-`n` prefix elimination operator.
* `Papers.arxiv_2609_16442.hasLeader_triangular_input`,
  `Papers.arxiv_2609_16442.hasLeader_triangularElimA`,
  `Papers.arxiv_2609_16442.isUnit_mem_saturationMonoid_triangular`,
  `Papers.arxiv_2609_16442.differentialSpan_triangular_sup_span_separant_eq_top`: leader,
  degree-one, unit initial/separant, saturation-monoid unit, and separant-coprimality theorems.
* `Papers.arxiv_2609_16442.isAutoreduced_range_triangularElimA`,
  `Papers.arxiv_2609_16442.isAutoreduced_image_Iic_triangularElimA`,
  `Papers.arxiv_2609_16442.differentialSpan_range_triangularElimA`,
  `Papers.arxiv_2609_16442.differentialSpan_image_Iic_triangularElimA`: global and finite
  truncation autoreducedness and differential ideal equivalence.
* `Papers.arxiv_2609_16442.existsUnique_differentialAeval_eq_zero_of_triangular`,
  `Papers.arxiv_2609_16442.mem_differentialSpan_range_triangular_iff_eq_zero`: unique parametric
  solution extension and coherent normal-form membership criterion.
* `Papers.arxiv_2609_16442.not_isAutoreduced_triangular_pair_rat`,
  `Papers.arxiv_2609_16442.isAutoreduced_eliminated_pair_rat`,
  `Papers.arxiv_2609_16442.differentialSpan_eliminated_pair_eq_rat`: concrete `ℚ` benchmarks
  separating unreduced triangular systems from their canonically eliminated autoreduced forms.

## Source correspondence

Corresponds to the differential-algebraic triangulation, back-substitution, autoreducedness, and
Rosenfeld coherence machinery used across Sections 2 and 4 of `arXiv:2609.16442v1`
(`template.tex`, lines 299–356 and 503–510).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_16442

open MvPolynomial

/-! ### 1. Triangular Order-Zero Linear Differential Systems and Coherence -/

section TriangularSystems

variable {R ι : Type*} [CommRing R]

/-- Canonical recursively eliminated right-hand side $\widetilde{G}_m \in R\{Y_\iota\}$ of a
triangular order-zero linear differential system $A_m = C(c_m) X_{\mathrm{idx}(m), 0} - G_m$,
eliminating all jets of `idx 0, ..., idx (m - 1)` from `G m`. -/
noncomputable def triangularElimG (idx : ℕ → ι) (c : ℕ → R) (hc : ∀ m, IsUnit (c m))
    (G : ℕ → MvPolynomial (ι × ℕ) R) (m : ℕ) : MvPolynomial (ι × ℕ) R :=
  WellFounded.fix Nat.lt_wfRel.wf (fun n ih ↦
    Nat.rec (motive := fun k ↦ k ≤ n → MvPolynomial (ι × ℕ) R → MvPolynomial (ι × ℕ) R)
      (fun _ F ↦ F)
      (fun k rec hk F ↦
        elimJetHom (idx k) (c k) (hc k) (ih k hk) (rec (Nat.le_of_succ_le hk) F))
      n le_rfl (G n)) m

/-- Canonical autoreduced order-zero linear differential polynomial
$\widetilde{A}_m := C(c_m) X_{\mathrm{idx}(m), 0} - \widetilde{G}_m$. -/
noncomputable def triangularElimA (idx : ℕ → ι) (c : ℕ → R) (hc : ∀ m, IsUnit (c m))
    (G : ℕ → MvPolynomial (ι × ℕ) R) (m : ℕ) : MvPolynomial (ι × ℕ) R :=
  C (c m) * X (idx m, 0) - triangularElimG idx c hc G m

/-- Definitional unfolding of `triangularElimA`. -/
theorem triangularElimA_def (idx : ℕ → ι) (c : ℕ → R) (hc : ∀ m, IsUnit (c m))
    (G : ℕ → MvPolynomial (ι × ℕ) R) (m : ℕ) :
    triangularElimA idx c hc G m = C (c m) * X (idx m, 0) - triangularElimG idx c hc G m := rfl

/-- Stage-`n` prefix jet elimination operator composing `elimJetHom (idx 0) ...`, ...,
`elimJetHom (idx (n - 1)) ...` along `triangularElimG`. -/
noncomputable def triangularElimUpTo (idx : ℕ → ι) (c : ℕ → R) (hc : ∀ m, IsUnit (c m))
    (G : ℕ → MvPolynomial (ι × ℕ) R) : ℕ → MvPolynomial (ι × ℕ) R → MvPolynomial (ι × ℕ) R
  | 0, F => F
  | k + 1, F =>
      elimJetHom (idx k) (c k) (hc k) (triangularElimG idx c hc G k)
        (triangularElimUpTo idx c hc G k F)

/-- Base case of `triangularElimUpTo` at stage `0`. -/
@[simp]
theorem triangularElimUpTo_zero (idx : ℕ → ι) (c : ℕ → R) (hc : ∀ m, IsUnit (c m))
    (G : ℕ → MvPolynomial (ι × ℕ) R) (F : MvPolynomial (ι × ℕ) R) :
    triangularElimUpTo idx c hc G 0 F = F := rfl

/-- Successor step of `triangularElimUpTo` at stage `k + 1`. -/
@[simp]
theorem triangularElimUpTo_succ (idx : ℕ → ι) (c : ℕ → R) (hc : ∀ m, IsUnit (c m))
    (G : ℕ → MvPolynomial (ι × ℕ) R) (k : ℕ) (F : MvPolynomial (ι × ℕ) R) :
    triangularElimUpTo idx c hc G (k + 1) F =
      elimJetHom (idx k) (c k) (hc k) (triangularElimG idx c hc G k)
        (triangularElimUpTo idx c hc G k F) := rfl

/-- Unfolding of `triangularElimG` via `triangularElimUpTo`:
`triangularElimG idx c hc G m = triangularElimUpTo idx c hc G m (G m)`. -/
theorem triangularElimG_eq_triangularElimUpTo (idx : ℕ → ι) (c : ℕ → R) (hc : ∀ m, IsUnit (c m))
    (G : ℕ → MvPolynomial (ι × ℕ) R) (m : ℕ) :
    triangularElimG idx c hc G m = triangularElimUpTo idx c hc G m (G m) := by
  have hfix : triangularElimG idx c hc G m =
      Nat.rec (motive := fun k ↦ k ≤ m → MvPolynomial (ι × ℕ) R → MvPolynomial (ι × ℕ) R)
        (fun _ F ↦ F)
        (fun k rec hk F ↦
          elimJetHom (idx k) (c k) (hc k) (triangularElimG idx c hc G k)
            (rec (Nat.le_of_succ_le hk) F))
        m le_rfl (G m) :=
    WellFounded.fix_eq Nat.lt_wfRel.wf _ m
  rw [hfix]
  suffices ∀ (n : ℕ) (hn : n ≤ m) (F : MvPolynomial (ι × ℕ) R),
      Nat.rec (motive := fun k ↦ k ≤ m → MvPolynomial (ι × ℕ) R → MvPolynomial (ι × ℕ) R)
        (fun _ F ↦ F)
        (fun k rec hk F ↦
          elimJetHom (idx k) (c k) (hc k) (triangularElimG idx c hc G k)
            (rec (Nat.le_of_succ_le hk) F))
        n hn F = triangularElimUpTo idx c hc G n F from this m le_rfl (G m)
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro hk F
    exact congrArg (elimJetHom (idx k) (c k) (hc k) (triangularElimG idx c hc G k))
      (ih (Nat.le_of_succ_le hk) F)

/-- Base case of `triangularElimG` at index `0`. -/
@[simp]
theorem triangularElimG_zero (idx : ℕ → ι) (c : ℕ → R) (hc : ∀ m, IsUnit (c m))
    (G : ℕ → MvPolynomial (ι × ℕ) R) :
    triangularElimG idx c hc G 0 = G 0 := by
  rw [triangularElimG_eq_triangularElimUpTo, triangularElimUpTo_zero]

/-- Ranking bound preservation for `triangularElimG`: if every variable of `G m` ranks strictly
below `(idx m, 0)` for all `m`, then every variable of `triangularElimG idx c hc G m` also ranks
strictly below `(idx m, 0)`. -/
theorem vars_triangularElimG_lt (rk : DifferentialRanking ι) (idx : ℕ → ι) (c : ℕ → R)
    (hc : ∀ m, IsUnit (c m)) {G : ℕ → MvPolynomial (ι × ℕ) R}
    (hG_lt : ∀ m, ∀ v ∈ (G m).vars, rk.lt v (idx m, 0)) :
    ∀ m, ∀ v ∈ (triangularElimG idx c hc G m).vars, rk.lt v (idx m, 0) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [triangularElimG_eq_triangularElimUpTo]
    suffices ∀ n ≤ m, ∀ v ∈ (triangularElimUpTo idx c hc G n (G m)).vars,
        rk.lt v (idx m, 0) from this m le_rfl
    intro n hn
    induction n with
    | zero => exact hG_lt m
    | succ l ihl =>
      intro v hv
      rw [triangularElimUpTo_succ] at hv
      obtain ⟨w, hw, hvw⟩ := exists_mem_vars_le_of_mem_vars_elimJetHom (hc l) rk
        (ih l (Nat.lt_of_succ_le hn)) hv
      exact rk.lt_of_le_of_lt hvw (ihl (Nat.le_of_succ_le hn) w hw)

/-- Purely parametric variable support of `triangularElimG`: under the triangular support
hypothesis on `G`, no jet `(idx k, r)` of any eliminated variable occurs in
`triangularElimG idx c hc G m`. -/
theorem notMem_vars_triangularElimG {idx : ℕ → ι} (c : ℕ → R) (hc : ∀ m, IsUnit (c m))
    {G : ℕ → MvPolynomial (ι × ℕ) R}
    (hG_tri : ∀ m, ∀ v ∈ (G m).vars, ∀ k : ℕ, v.1 = idx k → k < m) :
    ∀ m k r : ℕ, (idx k, r) ∉ (triangularElimG idx c hc G m).vars := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [triangularElimG_eq_triangularElimUpTo]
    suffices ∀ n ≤ m, ∀ k : ℕ, k < n ∨ m ≤ k →
        ∀ r : ℕ, (idx k, r) ∉ (triangularElimUpTo idx c hc G n (G m)).vars by
      intro k r; exact this m le_rfl k (lt_or_ge k m) r
    intro n hn
    induction n with
    | zero =>
      intro k hk r hmem
      have hkm : m ≤ k := hk.resolve_left (Nat.not_lt_zero k)
      exact Nat.not_lt.mpr hkm (hG_tri m (idx k, r) hmem k rfl)
    | succ l ihl =>
      intro k hk r
      rw [triangularElimUpTo_succ]
      have hl : l < m := Nat.lt_of_succ_le hn
      by_cases hkl : k = l
      · subst hkl; exact notMem_vars_elimJetHom (hc k) (ih k hl k) _ r
      · have hk' : k < l ∨ m ≤ k := by omega
        exact notMem_vars_elimJetHom_of_notMem_vars (hc l) (ihl hl.le k hk') (ih l hl k) r

/-- Over a nontrivial ring `R`, each input polynomial `C (c m) * X (idx m, 0) - G m` has leader
`(idx m, 0)` of degree `1` and unit initial and separant `C (c m)`. -/
theorem hasLeader_triangular_input [Nontrivial R] (rk : DifferentialRanking ι) (idx : ℕ → ι)
    (c : ℕ → R) (hc : ∀ m, IsUnit (c m)) {G : ℕ → MvPolynomial (ι × ℕ) R}
    (hG_lt : ∀ m, ∀ v ∈ (G m).vars, rk.lt v (idx m, 0)) (m : ℕ) :
    rk.HasLeader (C (c m) * X (idx m, 0) - G m) (idx m, 0) ∧
      (C (c m) * X (idx m, 0) - G m).degreeOf (idx m, 0) = 1 ∧
      rk.initial (C (c m) * X (idx m, 0) - G m) = C (c m) ∧
      rk.separant (C (c m) * X (idx m, 0) - G m) = C (c m) := by
  have hCc : (C (c m) : MvPolynomial (ι × ℕ) R) ≠ 0 := ((hc m).map C).ne_zero
  have hBv : ∀ v ∈ (-G m).vars, rk.lt v (idx m, 0) := by
    intro v hv; rw [MvPolynomial.vars_neg] at hv; exact hG_lt m v hv
  exact rk.hasLeader_degreeOf_initial_separant_of_linear (sub_eq_add_neg _ _) hCc (by simp) hBv

/-- Over a nontrivial ring `R`, each eliminated polynomial `triangularElimA idx c hc G m` has
leader `(idx m, 0)` of degree `1` and unit initial and separant `C (c m)`. -/
theorem hasLeader_triangularElimA [Nontrivial R] (rk : DifferentialRanking ι) (idx : ℕ → ι)
    (c : ℕ → R) (hc : ∀ m, IsUnit (c m)) {G : ℕ → MvPolynomial (ι × ℕ) R}
    (hG_lt : ∀ m, ∀ v ∈ (G m).vars, rk.lt v (idx m, 0)) (m : ℕ) :
    rk.HasLeader (triangularElimA idx c hc G m) (idx m, 0) ∧
      (triangularElimA idx c hc G m).degreeOf (idx m, 0) = 1 ∧
      rk.initial (triangularElimA idx c hc G m) = C (c m) ∧
      rk.separant (triangularElimA idx c hc G m) = C (c m) :=
  hasLeader_triangular_input rk idx c hc (vars_triangularElimG_lt rk idx c hc hG_lt) m

/-- Over a nontrivial ring `R`, every element of the initial–separant saturation monoid of a
triangular unit-coefficient order-zero linear family is a unit in `MvPolynomial (ι × ℕ) R`. -/
theorem isUnit_mem_saturationMonoid_triangular [Nontrivial R] (rk : DifferentialRanking ι)
    (idx : ℕ → ι) (c : ℕ → R) (hc : ∀ m, IsUnit (c m)) {G : ℕ → MvPolynomial (ι × ℕ) R}
    (hG_lt : ∀ m, ∀ v ∈ (G m).vars, rk.lt v (idx m, 0)) {H : MvPolynomial (ι × ℕ) R}
    (hH : H ∈ rk.saturationMonoid (Set.range fun m ↦ C (c m) * X (idx m, 0) - G m)) :
    IsUnit H := by
  refine rk.isUnit_of_mem_saturationMonoid ?_ ?_ hH
  · rintro _ ⟨m, rfl⟩
    rw [(hasLeader_triangular_input rk idx c hc hG_lt m).2.2.1]; exact (hc m).map C
  · rintro _ ⟨m, rfl⟩
    rw [(hasLeader_triangular_input rk idx c hc hG_lt m).2.2.2]; exact (hc m).map C

/-- Over a nontrivial ring `R`, adjoining the separant of any equation `A m` to the differential
ideal generated by `Set.range A` yields `⊤`. -/
theorem differentialSpan_triangular_sup_span_separant_eq_top [Nontrivial R]
    (rk : DifferentialRanking ι) (idx : ℕ → ι) (c : ℕ → R) (hc : ∀ m, IsUnit (c m))
    {G : ℕ → MvPolynomial (ι × ℕ) R} (hG_lt : ∀ m, ∀ v ∈ (G m).vars, rk.lt v (idx m, 0))
    (m : ℕ) :
    Ideal.differentialSpan (differentialDeriv R ι)
        (Set.range fun k ↦ C (c k) * X (idx k, 0) - G k) ⊔
      Ideal.span {rk.separant (C (c m) * X (idx m, 0) - G m)} = ⊤ := by
  apply Ideal.sup_span_singleton_eq_top_of_isUnit
  rw [(hasLeader_triangular_input rk idx c hc hG_lt m).2.2.2]
  exact (hc m).map C

/-- Over a nontrivial ring `R`, the canonical eliminated family `Set.range (triangularElimA ...)`
is autoreduced with respect to `rk`. -/
theorem isAutoreduced_range_triangularElimA [Nontrivial R] (rk : DifferentialRanking ι)
    {idx : ℕ → ι} (hidx : Function.Injective idx) (c : ℕ → R) (hc : ∀ m, IsUnit (c m))
    {G : ℕ → MvPolynomial (ι × ℕ) R}
    (hG_lt : ∀ m, ∀ v ∈ (G m).vars, rk.lt v (idx m, 0))
    (hG_tri : ∀ m, ∀ v ∈ (G m).vars, ∀ k : ℕ, v.1 = idx k → k < m) :
    rk.IsAutoreduced (Set.range (triangularElimA idx c hc G)) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro _ ⟨m, rfl⟩
    exact ⟨(idx m, 0), (hasLeader_triangularElimA rk idx c hc hG_lt m).1.mem_vars⟩
  · rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩ hne
    have hm : m₁ ≠ m₂ := fun h ↦ hne (congrArg _ h)
    obtain ⟨hL₂, hdeg₂, _, _⟩ := hasLeader_triangularElimA rk idx c hc hG_lt m₂
    rw [rk.isReducedWrt_of_hasLeader_zero_of_degreeOf_eq_one hL₂ hdeg₂]
    intro r hmem
    rw [triangularElimA_def, sub_eq_add_neg] at hmem
    rcases Finset.mem_union.mp (vars_add_subset _ _ hmem) with hvCX | hvG
    · rcases Finset.mem_union.mp (vars_mul _ _ hvCX) with hvC | hvX
      · simp at hvC
      · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvX
        exact hm (hidx (congrArg Prod.fst hvX).symm)
    · rw [MvPolynomial.vars_neg] at hvG
      exact notMem_vars_triangularElimG c hc hG_tri m₁ m₂ r hvG

/-- Over a nontrivial ring `R`, every finite truncation
`triangularElimA idx c hc G '' {m | m ≤ N}` is autoreduced with respect to `rk`. -/
theorem isAutoreduced_image_Iic_triangularElimA [Nontrivial R] (rk : DifferentialRanking ι)
    {idx : ℕ → ι} (hidx : Function.Injective idx) (c : ℕ → R) (hc : ∀ m, IsUnit (c m))
    {G : ℕ → MvPolynomial (ι × ℕ) R}
    (hG_lt : ∀ m, ∀ v ∈ (G m).vars, rk.lt v (idx m, 0))
    (hG_tri : ∀ m, ∀ v ∈ (G m).vars, ∀ k : ℕ, v.1 = idx k → k < m) (N : ℕ) :
    rk.IsAutoreduced (triangularElimA idx c hc G '' {m : ℕ | m ≤ N}) :=
  (isAutoreduced_range_triangularElimA rk hidx c hc hG_lt hG_tri).mono
    (Set.image_subset_range _ _)

private lemma sub_triangularElimUpTo_mem_differentialSpan (idx : ℕ → ι) (c : ℕ → R)
    (hc : ∀ m, IsUnit (c m)) (G : ℕ → MvPolynomial (ι × ℕ) R) (n : ℕ)
    (F : MvPolynomial (ι × ℕ) R) :
    F - triangularElimUpTo idx c hc G n F ∈
      Ideal.differentialSpan (differentialDeriv R ι)
        (triangularElimA idx c hc G '' {k : ℕ | k < n}) := by
  induction n with
  | zero => simp
  | succ l ih =>
    let J := Ideal.differentialSpan (differentialDeriv R ι)
      (triangularElimA idx c hc G '' {k : ℕ | k < l + 1})
    have h1 : F - triangularElimUpTo idx c hc G l F ∈ J :=
      Ideal.differentialSpan_mono (differentialDeriv R ι)
        (Set.image_mono fun _ hk ↦ Nat.lt_succ_of_lt hk) ih
    have h2 : triangularElimUpTo idx c hc G l F -
        triangularElimUpTo idx c hc G (l + 1) F ∈ J := by
      rw [triangularElimUpTo_succ]
      refine Ideal.differentialSpan_mono (differentialDeriv R ι) ?_
        (sub_elimJetHom_mem_differentialSpan (idx l) (c l) (hc l)
          (triangularElimG idx c hc G l) (triangularElimUpTo idx c hc G l F))
      rw [Set.singleton_subset_iff]
      exact ⟨l, show l < l + 1 from Nat.lt_succ_self l, rfl⟩
    have hsum := J.add_mem h1 h2
    rwa [sub_add_sub_cancel] at hsum

private lemma differentialSpan_image_lt_triangularElimA (idx : ℕ → ι) (c : ℕ → R)
    (hc : ∀ m, IsUnit (c m)) (G : ℕ → MvPolynomial (ι × ℕ) R) (M : ℕ) :
    Ideal.differentialSpan (differentialDeriv R ι)
        (triangularElimA idx c hc G '' {k : ℕ | k < M}) =
      Ideal.differentialSpan (differentialDeriv R ι)
        ((fun k ↦ C (c k) * X (idx k, 0) - G k) '' {k : ℕ | k < M}) := by
  let A : ℕ → MvPolynomial (ι × ℕ) R := fun k ↦ C (c k) * X (idx k, 0) - G k
  let A' := triangularElimA idx c hc G
  induction M with
  | zero => simp
  | succ m ih =>
    have hdiff : G m - triangularElimG idx c hc G m ∈
        Ideal.differentialSpan (differentialDeriv R ι) (A' '' {k : ℕ | k < m}) := by
      rw [triangularElimG_eq_triangularElimUpTo]
      exact sub_triangularElimUpTo_mem_differentialSpan idx c hc G m (G m)
    refine le_antisymm ?_ ?_
    · rw [Ideal.differentialSpan_le_iff (Ideal.isDifferential_differentialSpan _ _)]
      rintro _ ⟨k, hk, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkm | rfl
      · have hk_mem : A' k ∈ Ideal.differentialSpan (differentialDeriv R ι)
            (A' '' {j : ℕ | j < m}) := Ideal.mem_differentialSpan_of_mem _ ⟨k, hkm, rfl⟩
        rw [ih] at hk_mem
        exact Ideal.differentialSpan_mono (differentialDeriv R ι)
          (Set.image_mono fun _ hj ↦ Nat.lt_succ_of_lt hj) hk_mem
      · have hAm : A k ∈ Ideal.differentialSpan (differentialDeriv R ι)
            (A '' {j : ℕ | j < k + 1}) :=
          Ideal.mem_differentialSpan_of_mem _ ⟨k, show k < k + 1 from Nat.lt_succ_self k, rfl⟩
        have hdiff' : G k - triangularElimG idx c hc G k ∈
            Ideal.differentialSpan (differentialDeriv R ι) (A '' {j : ℕ | j < k}) := by
          rwa [← ih]
        have hGk : G k - triangularElimG idx c hc G k ∈
            Ideal.differentialSpan (differentialDeriv R ι) (A '' {j : ℕ | j < k + 1}) :=
          Ideal.differentialSpan_mono (differentialDeriv R ι)
            (Set.image_mono fun _ hj ↦ Nat.lt_succ_of_lt hj) hdiff'
        have heq : A' k = A k + (G k - triangularElimG idx c hc G k) := by
          rw [show A' k = triangularElimA idx c hc G k from rfl, triangularElimA_def]
          dsimp [A]; ring
        change A' k ∈ _
        rw [heq]; exact Ideal.add_mem _ hAm hGk
    · rw [Ideal.differentialSpan_le_iff (Ideal.isDifferential_differentialSpan _ _)]
      rintro _ ⟨k, hk, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkm | rfl
      · have hk_mem : A k ∈ Ideal.differentialSpan (differentialDeriv R ι)
            (A '' {j : ℕ | j < m}) := Ideal.mem_differentialSpan_of_mem _ ⟨k, hkm, rfl⟩
        rw [← ih] at hk_mem
        exact Ideal.differentialSpan_mono (differentialDeriv R ι)
          (Set.image_mono fun _ hj ↦ Nat.lt_succ_of_lt hj) hk_mem
      · have hA'k : A' k ∈ Ideal.differentialSpan (differentialDeriv R ι)
            (A' '' {j : ℕ | j < k + 1}) :=
          Ideal.mem_differentialSpan_of_mem _ ⟨k, show k < k + 1 from Nat.lt_succ_self k, rfl⟩
        have hGk : G k - triangularElimG idx c hc G k ∈
            Ideal.differentialSpan (differentialDeriv R ι) (A' '' {j : ℕ | j < k + 1}) :=
          Ideal.differentialSpan_mono (differentialDeriv R ι)
            (Set.image_mono fun _ hj ↦ Nat.lt_succ_of_lt hj) hdiff
        have heq : A k = A' k - (G k - triangularElimG idx c hc G k) := by
          rw [show A' k = triangularElimA idx c hc G k from rfl, triangularElimA_def]
          dsimp [A]; ring
        change A k ∈ _
        rw [heq]; exact Ideal.sub_mem _ hA'k hGk

/-- Finite-truncation differential ideal equivalence: for every `N : ℕ`, `{Ã 0, ..., Ã N}` and
`{A 0, ..., A N}` generate the exact same `(differentialDeriv R ι)`-differential ideal. -/
theorem differentialSpan_image_Iic_triangularElimA (idx : ℕ → ι) (c : ℕ → R)
    (hc : ∀ m, IsUnit (c m)) (G : ℕ → MvPolynomial (ι × ℕ) R) (N : ℕ) :
    Ideal.differentialSpan (differentialDeriv R ι)
        (triangularElimA idx c hc G '' {m : ℕ | m ≤ N}) =
      Ideal.differentialSpan (differentialDeriv R ι)
        ((fun m ↦ C (c m) * X (idx m, 0) - G m) '' {m : ℕ | m ≤ N}) := by
  have hset : {m : ℕ | m ≤ N} = {m : ℕ | m < N + 1} := by ext m; exact Nat.lt_succ_iff.symm
  rw [hset]
  exact differentialSpan_image_lt_triangularElimA idx c hc G (N + 1)

/-- Global differential ideal equivalence: `Set.range (triangularElimA idx c hc G)` and
`Set.range (fun m ↦ C (c m) * X (idx m, 0) - G m)` generate the exact same
`(differentialDeriv R ι)`-differential ideal. -/
theorem differentialSpan_range_triangularElimA (idx : ℕ → ι) (c : ℕ → R)
    (hc : ∀ m, IsUnit (c m)) (G : ℕ → MvPolynomial (ι × ℕ) R) :
    Ideal.differentialSpan (differentialDeriv R ι) (Set.range (triangularElimA idx c hc G)) =
      Ideal.differentialSpan (differentialDeriv R ι)
        (Set.range fun m ↦ C (c m) * X (idx m, 0) - G m) := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.differentialSpan_le_iff (Ideal.isDifferential_differentialSpan _ _)]
    rintro _ ⟨m, rfl⟩
    have hmem : triangularElimA idx c hc G m ∈
        Ideal.differentialSpan (differentialDeriv R ι)
          (triangularElimA idx c hc G '' {k : ℕ | k ≤ m}) :=
      Ideal.mem_differentialSpan_of_mem _ ⟨m, show m ≤ m from le_rfl, rfl⟩
    rw [differentialSpan_image_Iic_triangularElimA idx c hc G m] at hmem
    exact Ideal.differentialSpan_mono (differentialDeriv R ι) (Set.image_subset_range _ _) hmem
  · rw [Ideal.differentialSpan_le_iff (Ideal.isDifferential_differentialSpan _ _)]
    rintro _ ⟨m, rfl⟩
    have hmem : C (c m) * X (idx m, 0) - G m ∈
        Ideal.differentialSpan (differentialDeriv R ι)
          ((fun k ↦ C (c k) * X (idx k, 0) - G k) '' {k : ℕ | k ≤ m}) :=
      Ideal.mem_differentialSpan_of_mem _ ⟨m, show m ≤ m from le_rfl, rfl⟩
    rw [← differentialSpan_image_Iic_triangularElimA idx c hc G m] at hmem
    exact Ideal.differentialSpan_mono (differentialDeriv R ι) (Set.image_subset_range _ _) hmem

/-- Canonical extension of a baseline assignment `φ₀ : ι → B` to a solution `φ : ι → B` of a
triangular order-zero linear differential system over `(B, DB)`. -/
noncomputable def triangularExtendAssignment {B : Type*} [CommRing B] [Algebra R B]
    (DB : Derivation R B B) (idx : ℕ → ι) (c : ℕ → R) (hc : ∀ m, IsUnit (c m))
    (G : ℕ → MvPolynomial (ι × ℕ) R) (φ₀ : ι → B) (i : ι) : B :=
  @dite _ (i ∈ Set.range idx) (Classical.propDecidable _)
    (fun h ↦ (↑(hc h.choose).unit⁻¹ : R) •
      differentialAeval DB φ₀ (triangularElimG idx c hc G h.choose))
    (fun _ ↦ φ₀ i)

/-- Definitional unfolding of `triangularExtendAssignment`. -/
theorem triangularExtendAssignment_def {B : Type*} [CommRing B] [Algebra R B]
    (DB : Derivation R B B) (idx : ℕ → ι) (c : ℕ → R) (hc : ∀ m, IsUnit (c m))
    (G : ℕ → MvPolynomial (ι × ℕ) R) (φ₀ : ι → B) (i : ι) :
    triangularExtendAssignment DB idx c hc G φ₀ i =
      @dite _ (i ∈ Set.range idx) (Classical.propDecidable _)
        (fun h ↦ (↑(hc h.choose).unit⁻¹ : R) •
          differentialAeval DB φ₀ (triangularElimG idx c hc G h.choose))
        (fun _ ↦ φ₀ i) := rfl

private lemma triangularExtendAssignment_of_notMem {B : Type*} [CommRing B] [Algebra R B]
    (DB : Derivation R B B) (idx : ℕ → ι) (c : ℕ → R) (hc : ∀ m, IsUnit (c m))
    (G : ℕ → MvPolynomial (ι × ℕ) R) (φ₀ : ι → B) {i : ι} (hi : i ∉ Set.range idx) :
    triangularExtendAssignment DB idx c hc G φ₀ i = φ₀ i := by
  rw [triangularExtendAssignment_def]; simp [hi]

private lemma triangularExtendAssignment_idx {B : Type*} [CommRing B] [Algebra R B]
    (DB : Derivation R B B) {idx : ℕ → ι} (hidx : Function.Injective idx) (c : ℕ → R)
    (hc : ∀ m, IsUnit (c m)) (G : ℕ → MvPolynomial (ι × ℕ) R) (φ₀ : ι → B) (m : ℕ) :
    triangularExtendAssignment DB idx c hc G φ₀ (idx m) =
      (↑(hc m).unit⁻¹ : R) • differentialAeval DB φ₀ (triangularElimG idx c hc G m) := by
  have hmem : idx m ∈ Set.range idx := ⟨m, rfl⟩
  rw [triangularExtendAssignment_def]
  simp only [hmem, ↓reduceDIte]
  exact congrArg
    (fun n ↦ (↑(hc n).unit⁻¹ : R) • differentialAeval DB φ₀ (triangularElimG idx c hc G n))
    (hidx hmem.choose_spec)

private lemma differentialAeval_congr_parametric {B : Type*} [CommRing B] [Algebra R B]
    (DB : Derivation R B B) {idx : ℕ → ι} {ψ₁ ψ₂ : ι → B}
    (hψ : ∀ i ∉ Set.range idx, ψ₁ i = ψ₂ i) {Q : MvPolynomial (ι × ℕ) R}
    (hQ : ∀ k r : ℕ, (idx k, r) ∉ Q.vars) :
    differentialAeval DB ψ₁ Q = differentialAeval DB ψ₂ Q := by
  change differentialEval₂Hom (algebraMap R B) DB ψ₁ Q =
    differentialEval₂Hom (algebraMap R B) DB ψ₂ Q
  rw [differentialEval₂Hom_def, differentialEval₂Hom_def]
  refine eval₂Hom_congr' rfl (fun p hp _ ↦ ?_) rfl
  have hpnot : p.1 ∉ Set.range idx := by
    rintro ⟨k, hk⟩; exact hQ k p.2 (by rwa [← Prod.eta p, ← hk] at hp)
  rw [hψ p.1 hpnot]

/-- **Unique Parametric Solution Extension**: for any commutative `R`-algebra `B` equipped with an
`R`-derivation `DB` and any baseline assignment `φ₀ : ι → B`, there exists a unique `φ : ι → B`
agreeing with `φ₀` outside `Set.range idx` and annihilating every equation
`C (c m) * X (idx m, 0) - G m` under `differentialAeval DB φ`. -/
theorem existsUnique_differentialAeval_eq_zero_of_triangular {B : Type*} [CommRing B]
    [Algebra R B] (DB : Derivation R B B) {idx : ℕ → ι} (hidx : Function.Injective idx)
    (c : ℕ → R) (hc : ∀ m, IsUnit (c m)) {G : ℕ → MvPolynomial (ι × ℕ) R}
    (hG_tri : ∀ m, ∀ v ∈ (G m).vars, ∀ k : ℕ, v.1 = idx k → k < m) (φ₀ : ι → B) :
    ∃! φ : ι → B,
      (∀ i ∉ Set.range idx, φ i = φ₀ i) ∧
        ∀ m : ℕ, differentialAeval DB φ (C (c m) * X (idx m, 0) - G m) = 0 := by
  let φ := triangularExtendAssignment DB idx c hc G φ₀
  have hφ₀ : ∀ i ∉ Set.range idx, φ i = φ₀ i :=
    fun i hi ↦ triangularExtendAssignment_of_notMem DB idx c hc G φ₀ hi
  have hparam := notMem_vars_triangularElimG c hc hG_tri
  have hφA' : ∀ m : ℕ, differentialAeval DB φ (triangularElimA idx c hc G m) = 0 := fun m ↦ by
    rw [triangularElimA_def, map_sub, map_mul, differentialAeval_C, differentialAeval_X,
      Function.iterate_zero, id_eq, ← Algebra.smul_def]
    dsimp only [φ]
    rw [triangularExtendAssignment_idx DB hidx c hc G φ₀ m, smul_smul, IsUnit.mul_val_inv,
      one_smul, differentialAeval_congr_parametric DB hφ₀ (hparam m), sub_self]
  have hspan : Ideal.differentialSpan (differentialDeriv R ι)
      (Set.range fun m ↦ C (c m) * X (idx m, 0) - G m) ≤ vanishingDifferentialIdeal DB φ := by
    rw [← differentialSpan_range_triangularElimA idx c hc G,
      differentialSpan_le_vanishingDifferentialIdeal_iff]
    rintro _ ⟨m, rfl⟩; exact mem_vanishingDifferentialIdeal_iff.mpr (hφA' m)
  refine ⟨φ, ⟨hφ₀, fun m ↦ mem_vanishingDifferentialIdeal_iff.mp (hspan
    (Ideal.mem_differentialSpan_of_mem _ ⟨m, rfl⟩))⟩, ?_⟩
  rintro ψ ⟨hψ₀, hψA⟩
  have hψspan : Ideal.differentialSpan (differentialDeriv R ι)
      (Set.range (triangularElimA idx c hc G)) ≤ vanishingDifferentialIdeal DB ψ := by
    rw [differentialSpan_range_triangularElimA idx c hc G,
      differentialSpan_le_vanishingDifferentialIdeal_iff]
    rintro _ ⟨m, rfl⟩; exact mem_vanishingDifferentialIdeal_iff.mpr (hψA m)
  ext i
  by_cases hi : i ∈ Set.range idx
  · obtain ⟨m, rfl⟩ := hi
    have h0 : differentialAeval DB ψ (triangularElimA idx c hc G m) = 0 :=
      mem_vanishingDifferentialIdeal_iff.mp (hψspan
        (Ideal.mem_differentialSpan_of_mem _ ⟨m, rfl⟩))
    rw [triangularElimA_def, map_sub, map_mul, differentialAeval_C, differentialAeval_X,
      Function.iterate_zero, id_eq, ← Algebra.smul_def,
      differentialAeval_congr_parametric DB hψ₀ (hparam m), sub_eq_zero] at h0
    have hmul := congrArg ((↑(hc m).unit⁻¹ : R) • ·) h0
    rw [smul_smul, IsUnit.val_inv_mul, one_smul] at hmul
    exact hmul.trans (triangularExtendAssignment_idx DB hidx c hc G φ₀ m).symm
  · exact (hψ₀ i hi).trans (hφ₀ i hi).symm

private lemma differentialAeval_differentialX_self (Q : MvPolynomial (ι × ℕ) R) :
    differentialAeval (differentialDeriv R ι) (fun i ↦ differentialX R i) Q = Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => rw [differentialAeval_C, algebraMap_eq]
  | add P₁ P₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂]
  | mul_X P p ih => rw [map_mul, ih, differentialAeval_X, iterate_differentialDeriv_differentialX]

/-- **Coherent Normal-Form Membership**: a purely parametric polynomial `Q` (involving no jets
`(idx k, r)`) belongs to the differential ideal generated by a triangular order-zero linear system
if and only if `Q = 0`. -/
theorem mem_differentialSpan_range_triangular_iff_eq_zero {idx : ℕ → ι}
    (hidx : Function.Injective idx) (c : ℕ → R) (hc : ∀ m, IsUnit (c m))
    {G : ℕ → MvPolynomial (ι × ℕ) R}
    (hG_tri : ∀ m, ∀ v ∈ (G m).vars, ∀ k : ℕ, v.1 = idx k → k < m)
    {Q : MvPolynomial (ι × ℕ) R} (hQ : ∀ k r : ℕ, (idx k, r) ∉ Q.vars) :
    Q ∈ Ideal.differentialSpan (differentialDeriv R ι)
        (Set.range fun m ↦ C (c m) * X (idx m, 0) - G m) ↔ Q = 0 := by
  refine ⟨fun hmem ↦ ?_, fun h0 ↦ h0 ▸ zero_mem _⟩
  obtain ⟨φ, ⟨hφ₀, hφA⟩, _⟩ := existsUnique_differentialAeval_eq_zero_of_triangular
    (differentialDeriv R ι) hidx c hc hG_tri (fun i ↦ differentialX R i)
  have hker : Ideal.differentialSpan (differentialDeriv R ι)
      (Set.range fun m ↦ C (c m) * X (idx m, 0) - G m) ≤
      vanishingDifferentialIdeal (differentialDeriv R ι) φ := by
    rw [differentialSpan_le_vanishingDifferentialIdeal_iff]
    rintro _ ⟨m, rfl⟩; exact mem_vanishingDifferentialIdeal_iff.mpr (hφA m)
  have hQ0 : differentialAeval (differentialDeriv R ι) φ Q = 0 :=
    mem_vanishingDifferentialIdeal_iff.mp (hker hmem)
  rw [differentialAeval_congr_parametric (differentialDeriv R ι) hφ₀ hQ,
    differentialAeval_differentialX_self] at hQ0
  exact hQ0

end TriangularSystems

/-! ### 2. Concrete Benchmarks on `MvPolynomial (ℕ × ℕ) ℚ` -/

section ConcreteBenchmarks

private noncomputable def benchG : ℕ → MvPolynomial (ℕ × ℕ) ℚ
  | 0 => X (0, 0)
  | 1 => X (1, 1)
  | _ + 2 => 0

private lemma benchG_lt :
    ∀ m, ∀ v ∈ (benchG m).vars, (DifferentialRanking.elimination ℕ).lt v (m + 1, 0)
  | 0, v, hv => by rw [benchG, MvPolynomial.vars_X, Finset.mem_singleton] at hv; subst hv; simp
  | 1, v, hv => by rw [benchG, MvPolynomial.vars_X, Finset.mem_singleton] at hv; subst hv; simp
  | _ + 2, _, hv => by simp [benchG] at hv

private lemma benchG_tri :
    ∀ m, ∀ v ∈ (benchG m).vars, ∀ k : ℕ, v.1 = k + 1 → k < m
  | 0, v, hv, k, hk => by
    rw [benchG, MvPolynomial.vars_X, Finset.mem_singleton] at hv; subst hv; simp at hk
  | 1, v, hv, k, hk => by
    rw [benchG, MvPolynomial.vars_X, Finset.mem_singleton] at hv; subst hv; dsimp at hk; omega
  | _ + 2, _, hv, _, _ => by simp [benchG] at hv

private lemma triangularElimA_bench_zero :
    triangularElimA (fun m : ℕ ↦ m + 1) (fun _ ↦ 1) (fun _ ↦ isUnit_one) benchG 0 =
      (X (1, 0) - X (0, 0) : MvPolynomial (ℕ × ℕ) ℚ) := by
  rw [triangularElimA_def]; simp [benchG]

private lemma triangularElimA_bench_one :
    triangularElimA (fun m : ℕ ↦ m + 1) (fun _ ↦ 1) (fun _ ↦ isUnit_one) benchG 1 =
      (X (2, 0) - X (0, 1) : MvPolynomial (ℕ × ℕ) ℚ) := by
  have hG1 : triangularElimG (fun m : ℕ ↦ m + 1) (fun _ ↦ (1 : ℚ)) (fun _ ↦ isUnit_one)
      benchG 1 = X (0, 1) := by
    rw [triangularElimG_eq_triangularElimUpTo, triangularElimUpTo_succ, triangularElimUpTo_zero]
    simp [benchG]
  rw [triangularElimA_def, hG1]; simp

private lemma image_Iic_one_eq_pair {α : Type*} (f : ℕ → α) :
    f '' {m : ℕ | m ≤ 1} = {f 0, f 1} := by
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩

/-- Negative benchmark on `MvPolynomial (ℕ × ℕ) ℚ`: the triangular pair
`{X (1, 0) - X (0, 0), X (2, 0) - X (1, 1)}` is *not* autoreduced under
`DifferentialRanking.elimination ℕ` because `X (2, 0) - X (1, 1)` contains the proper derivative
`X (1, 1)` of the leader `(1, 0)` of `X (1, 0) - X (0, 0)`. -/
theorem not_isAutoreduced_triangular_pair_rat :
    ¬ (DifferentialRanking.elimination ℕ).IsAutoreduced
      ({X (1, 0) - X (0, 0), X (2, 0) - X (1, 1)} : Set (MvPolynomial (ℕ × ℕ) ℚ)) := by
  intro hAuto
  have hL0 : (DifferentialRanking.elimination ℕ).HasLeader
      (X (1, 0) - X (0, 0) : MvPolynomial (ℕ × ℕ) ℚ) (1, 0) := by
    simpa only [benchG, map_one, one_mul] using
      (hasLeader_triangular_input (DifferentialRanking.elimination ℕ)
        (fun m ↦ m + 1) (fun _ ↦ (1 : ℚ)) (fun _ ↦ isUnit_one) benchG_lt 0).1
  have hL1 : (DifferentialRanking.elimination ℕ).HasLeader
      (X (2, 0) - X (1, 1) : MvPolynomial (ℕ × ℕ) ℚ) (2, 0) := by
    simpa only [benchG, map_one, one_mul] using
      (hasLeader_triangular_input (DifferentialRanking.elimination ℕ)
        (fun m ↦ m + 1) (fun _ ↦ (1 : ℚ)) (fun _ ↦ isUnit_one) benchG_lt 1).1
  have hne : (X (2, 0) - X (1, 1) : MvPolynomial (ℕ × ℕ) ℚ) ≠ X (1, 0) - X (0, 0) := by
    intro heq
    have hu := (heq ▸ hL1).unique hL0
    simp at hu
  have hnot := (hAuto.2 (Or.inr rfl) (Or.inl rfl) hne).1 1 0 hL0 0
  apply hnot
  rw [mem_vars_iff_mem_support]
  refine ⟨Finsupp.single (1, 1) 1, ?_, by simp⟩
  rw [mem_support_iff, coeff_sub]
  simp [coeff_X, Finsupp.single_eq_single_iff]

/-- Positive benchmark on `MvPolynomial (ℕ × ℕ) ℚ`: the canonically eliminated pair
`{X (1, 0) - X (0, 0), X (2, 0) - X (0, 1)}` is autoreduced under
`DifferentialRanking.elimination ℕ`. -/
theorem isAutoreduced_eliminated_pair_rat :
    (DifferentialRanking.elimination ℕ).IsAutoreduced
      ({X (1, 0) - X (0, 0), X (2, 0) - X (0, 1)} : Set (MvPolynomial (ℕ × ℕ) ℚ)) := by
  have h := isAutoreduced_image_Iic_triangularElimA (DifferentialRanking.elimination ℕ)
    (fun _ _ h ↦ Nat.succ.inj h) (fun _ ↦ (1 : ℚ)) (fun _ ↦ isUnit_one) benchG_lt benchG_tri 1
  rwa [image_Iic_one_eq_pair, triangularElimA_bench_zero, triangularElimA_bench_one] at h

/-- Ideal equivalence benchmark on `MvPolynomial (ℕ × ℕ) ℚ`: the autoreduced pair
`{X (1, 0) - X (0, 0), X (2, 0) - X (0, 1)}` generates the exact same differential ideal as the
unreduced triangular pair `{X (1, 0) - X (0, 0), X (2, 0) - X (1, 1)}`. -/
theorem differentialSpan_eliminated_pair_eq_rat :
    Ideal.differentialSpan (differentialDeriv ℚ ℕ)
        ({X (1, 0) - X (0, 0), X (2, 0) - X (0, 1)} : Set (MvPolynomial (ℕ × ℕ) ℚ)) =
      Ideal.differentialSpan (differentialDeriv ℚ ℕ)
        {X (1, 0) - X (0, 0), X (2, 0) - X (1, 1)} := by
  have h := differentialSpan_image_Iic_triangularElimA (fun m : ℕ ↦ m + 1) (fun _ ↦ (1 : ℚ))
    (fun _ ↦ isUnit_one) benchG 1
  rw [image_Iic_one_eq_pair, image_Iic_one_eq_pair, triangularElimA_bench_zero,
    triangularElimA_bench_one] at h
  simpa [benchG] using h

end ConcreteBenchmarks

end Papers.arxiv_2609_16442

end
