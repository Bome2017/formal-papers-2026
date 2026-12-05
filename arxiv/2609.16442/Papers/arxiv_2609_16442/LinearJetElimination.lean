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

public import PaperLib.RingTheory.Derivation.Autoreduced

import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Single-Variable Order-Zero Linear Jet Elimination

This module develops the single-variable order-zero linear jet elimination `R`-algebra
endomorphism `elimJetHom` associated to a unit-coefficient relation $C(c) X_{i, 0} - G$ in
`MvPolynomial (ι × ℕ) R`, establishing variable elimination, differential-ranking upper bounds,
differential ideal congruence, and differential evaluation invariance under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_16442.elimJetHom`, `Papers.arxiv_2609_16442.elimJetHom_def`:
  single-variable order-zero linear jet elimination `R`-algebra endomorphism and its definitional
  unfolding.
* `Papers.arxiv_2609_16442.elimJetHom_X_self`, `Papers.arxiv_2609_16442.elimJetHom_X_of_ne`,
  `Papers.arxiv_2609_16442.elimJetHom_C`,
  `Papers.arxiv_2609_16442.elimJetHom_eq_self_of_forall_notMem_vars`: action on jet generators,
  constants, and polynomials not involving jets of `i`.
* `Papers.arxiv_2609_16442.notMem_vars_elimJetHom`,
  `Papers.arxiv_2609_16442.exists_mem_vars_le_of_mem_vars_elimJetHom`,
  `Papers.arxiv_2609_16442.notMem_vars_elimJetHom_of_notMem_vars`: variable-elimination,
  ranking upper-bound, and non-occurrence preservation properties.
* `Papers.arxiv_2609_16442.sub_elimJetHom_mem_differentialSpan`,
  `Papers.arxiv_2609_16442.differentialAeval_elimJetHom`: differential ideal congruence and
  differential evaluation invariance.

## Source correspondence

Corresponds to the single-step differential pseudo-division and jet-substitution machinery used
across Sections 2 and 4 of `arXiv:2609.16442v1` (`template.tex`,
lines 299–356 and 503–510).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_16442

open MvPolynomial

/-! ### Single-Variable Order-Zero Linear Jet Elimination -/

section LinearJetElimination

variable {R ι : Type*} [CommRing R]

private lemma mem_vars_X_eq' {q v : ι × ℕ}
    (hv : v ∈ (X q : MvPolynomial (ι × ℕ) R).vars) : v = q := by
  obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
  rw [Finset.mem_singleton.mp (support_monomial_subset hm)] at hmv
  exact Finset.mem_singleton.mp (Finsupp.support_single_subset hmv)

private lemma mem_vars_aeval' {σ τ : Type*} (f : σ → MvPolynomial τ R)
    (F : MvPolynomial σ R) {v : τ} (hv : v ∈ (aeval f F).vars) :
    ∃ w ∈ F.vars, v ∈ (f w).vars := by
  rw [aeval_eq_bind₁] at hv; exact mem_vars_bind₁ f F hv

private lemma mem_vars_iterate_differentialDeriv' (G : MvPolynomial (ι × ℕ) R) (k : ℕ)
    {v : ι × ℕ} (hv : v ∈ ((⇑(differentialDeriv R ι))^[k] G).vars) :
    ∃ u ∈ G.vars, v.1 = u.1 ∧ u.2 ≤ v.2 ∧ v.2 ≤ u.2 + k := by
  induction k generalizing v with
  | zero => exact ⟨v, hv, rfl, le_rfl, le_rfl⟩
  | succ k ih =>
    classical
    rw [Function.iterate_succ_apply', differentialDeriv_eq_sum_vars_pderiv] at hv
    obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hv)
    rcases Finset.mem_union.mp (vars_mul _ _ hvp) with hvX | hvpd
    · rw [mem_vars_X_eq' hvX]
      obtain ⟨u, hu, h1, h2, h3⟩ := ih hp; exact ⟨u, hu, h1, by omega, by omega⟩
    · obtain ⟨u, hu, h1, h2, h3⟩ := ih (vars_pderiv_subset p _ hvpd)
      exact ⟨u, hu, h1, h2, by omega⟩

private lemma iterate_differentialDeriv_C_mul' (r : R) (k : ℕ) (G : MvPolynomial (ι × ℕ) R) :
    (⇑(differentialDeriv R ι))^[k] (C r * G) = C r * (⇑(differentialDeriv R ι))^[k] G := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      ← smul_eq_C_mul, Derivation.map_smul, smul_eq_C_mul]

/-- Single-variable order-zero linear jet elimination endomorphism on `MvPolynomial (ι × ℕ) R`
associated to `C c * X (i, 0) - G` (`hc : IsUnit c`), sending `X (i, k)` to
`C (↑hc.unit⁻¹) * (differentialDeriv R ι)^[k] G` and fixing `X (j, k)` for `j ≠ i`. -/
noncomputable def elimJetHom (i : ι) (c : R) (hc : IsUnit c) (G : MvPolynomial (ι × ℕ) R) :
    MvPolynomial (ι × ℕ) R →ₐ[R] MvPolynomial (ι × ℕ) R :=
  let _ : DecidableEq ι := Classical.decEq ι
  aeval fun p : ι × ℕ ↦
    if p.1 = i then C (↑hc.unit⁻¹ : R) * (⇑(differentialDeriv R ι))^[p.2] G else X p

/-- Definitional unfolding of `elimJetHom`. -/
theorem elimJetHom_def (i : ι) (c : R) (hc : IsUnit c) (G : MvPolynomial (ι × ℕ) R) :
    elimJetHom i c hc G =
      (let _ : DecidableEq ι := Classical.decEq ι
      aeval fun p : ι × ℕ ↦
        if p.1 = i then C (↑hc.unit⁻¹ : R) * (⇑(differentialDeriv R ι))^[p.2] G else X p) := rfl

/-- Action of `elimJetHom i c hc G` on jets `X (i, k)` of the eliminated variable `i`. -/
@[simp, grind =]
theorem elimJetHom_X_self (i : ι) (c : R) (hc : IsUnit c) (G : MvPolynomial (ι × ℕ) R) (k : ℕ) :
    elimJetHom i c hc G (X (i, k)) =
      C (↑hc.unit⁻¹ : R) * (⇑(differentialDeriv R ι))^[k] G := by
  rw [elimJetHom_def]; simp

/-- Action of `elimJetHom i c hc G` on jets `X (j, k)` of any other variable `j ≠ i`. -/
@[simp, grind =]
theorem elimJetHom_X_of_ne {i j : ι} (hj : j ≠ i) (c : R) (hc : IsUnit c)
    (G : MvPolynomial (ι × ℕ) R) (k : ℕ) :
    elimJetHom i c hc G (X (j, k)) = X (j, k) := by
  rw [elimJetHom_def]; simp [hj]

/-- `elimJetHom i c hc G` fixes constant polynomials `C r`. -/
theorem elimJetHom_C (i : ι) (c : R) (hc : IsUnit c) (G : MvPolynomial (ι × ℕ) R) (r : R) :
    elimJetHom i c hc G (C r) = C r :=
  aeval_C _ r

/-- `elimJetHom i c hc G` acts as the identity on any polynomial involving no jets of `i`. -/
theorem elimJetHom_eq_self_of_forall_notMem_vars {i : ι} (c : R) (hc : IsUnit c)
    (G : MvPolynomial (ι × ℕ) R) {F : MvPolynomial (ι × ℕ) R} (hF : ∀ k : ℕ, (i, k) ∉ F.vars) :
    elimJetHom i c hc G F = F := by
  change (elimJetHom i c hc G).toRingHom F = RingHom.id _ F
  refine hom_congr_vars (by ext r; simp) (fun p hp _ ↦ ?_) rfl
  have hne : p.1 ≠ i := fun heq ↦ hF p.2 (by rwa [← Prod.eta p, heq] at hp)
  simpa using elimJetHom_X_of_ne hne c hc G p.2

private lemma mem_vars_elimJetHom_cases {i : ι} {c : R} {hc : IsUnit c}
    {G F : MvPolynomial (ι × ℕ) R} {v : ι × ℕ} (hv : v ∈ (elimJetHom i c hc G F).vars) :
    (v ∈ F.vars ∧ v.1 ≠ i) ∨
      ∃ k : ℕ, (i, k) ∈ F.vars ∧ ∃ u ∈ G.vars, v.1 = u.1 ∧ u.2 ≤ v.2 ∧ v.2 ≤ u.2 + k := by
  classical
  rw [elimJetHom_def] at hv
  obtain ⟨w, hw, hvw⟩ := mem_vars_aeval' _ F hv
  split_ifs at hvw with hwi
  · right
    have hw' : (i, w.2) ∈ F.vars := by rwa [← hwi]
    rcases Finset.mem_union.mp (vars_mul _ _ hvw) with hvC | hvD
    · simp at hvC
    · exact ⟨w.2, hw', mem_vars_iterate_differentialDeriv' G w.2 hvD⟩
  · left; rw [mem_vars_X_eq' hvw]; exact ⟨hw, hwi⟩

/-- When `G` involves no jets `(i, k)` of `i`, `elimJetHom i c hc G F` eliminates all jets of `i`
from every `F`. -/
theorem notMem_vars_elimJetHom {i : ι} {c : R} (hc : IsUnit c) {G : MvPolynomial (ι × ℕ) R}
    (hG : ∀ k : ℕ, (i, k) ∉ G.vars) (F : MvPolynomial (ι × ℕ) R) (k : ℕ) :
    (i, k) ∉ (elimJetHom i c hc G F).vars := by
  intro hv
  rcases mem_vars_elimJetHom_cases hv with ⟨_, hne⟩ | ⟨_, _, u, huG, hu1, _, _⟩
  · exact hne rfl
  · exact hG u.2 (by rwa [← Prod.eta u, ← hu1] at huG)

/-- Ranking upper bound for `elimJetHom`: if every variable of `G` ranks strictly below `(i, 0)`,
then every variable of `elimJetHom i c hc G F` is bounded above in `rk` by some variable of
`F`. -/
theorem exists_mem_vars_le_of_mem_vars_elimJetHom {i : ι} {c : R} (hc : IsUnit c)
    {G F : MvPolynomial (ι × ℕ) R} (rk : DifferentialRanking ι)
    (hG : ∀ u ∈ G.vars, rk.lt u (i, 0)) {v : ι × ℕ}
    (hv : v ∈ (elimJetHom i c hc G F).vars) :
    ∃ w ∈ F.vars, rk.le v w := by
  rcases mem_vars_elimJetHom_cases hv with ⟨hvF, _⟩ | ⟨k, hkF, u, huG, hu1, _, huv⟩
  · exact ⟨v, hvF, rk.le_refl v⟩
  · refine ⟨(i, k), hkF, rk.le_of_lt ?_⟩
    have h1 : rk.le v (u.1, u.2 + k) := by rw [← Prod.eta v, hu1]; exact rk.le_of_snd_le huv
    have h2 : rk.lt (u.1, u.2 + k) (i, k) := by simpa using rk.add_lt_add_right (hG u huG) k
    exact rk.lt_of_le_of_lt h1 h2

/-- Primary-variable non-occurrence is preserved by `elimJetHom` whenever neither `F` nor `G`
involves jets of `j`. -/
theorem notMem_vars_elimJetHom_of_notMem_vars {i j : ι} {c : R} (hc : IsUnit c)
    {G F : MvPolynomial (ι × ℕ) R} (hF : ∀ k : ℕ, (j, k) ∉ F.vars)
    (hG : ∀ k : ℕ, (j, k) ∉ G.vars) (k : ℕ) :
    (j, k) ∉ (elimJetHom i c hc G F).vars := by
  intro hv
  rcases mem_vars_elimJetHom_cases hv with ⟨hvF, _⟩ | ⟨_, _, u, huG, hu1, _, _⟩
  · exact hF k hvF
  · exact hG u.2 (by rwa [← Prod.eta u, ← hu1] at huG)

/-- Differential ideal congruence for `elimJetHom`: `F - elimJetHom i c hc G F` lies in the
differential ideal generated by `C c * X (i, 0) - G`. -/
theorem sub_elimJetHom_mem_differentialSpan (i : ι) (c : R) (hc : IsUnit c)
    (G F : MvPolynomial (ι × ℕ) R) :
    F - elimJetHom i c hc G F ∈
      Ideal.differentialSpan (differentialDeriv R ι) {C c * X (i, 0) - G} := by
  let J := Ideal.differentialSpan (differentialDeriv R ι) {C c * X (i, 0) - G}
  have hJ : J.IsDifferential (differentialDeriv R ι) :=
    Ideal.isDifferential_differentialSpan (differentialDeriv R ι) _
  have hbase : X (i, 0) - C (↑hc.unit⁻¹ : R) * G ∈ J := by
    have hmem : C c * X (i, 0) - G ∈ J :=
      Ideal.mem_differentialSpan_of_mem _ (Set.mem_singleton _)
    have hmul := J.mul_mem_left (C (↑hc.unit⁻¹ : R)) hmem
    have hunit : C (↑hc.unit⁻¹ : R) * (C c * X (i, 0) - G) =
        X (i, 0) - C (↑hc.unit⁻¹ : R) * G := by
      rw [mul_sub, ← mul_assoc, ← map_mul, IsUnit.val_inv_mul, map_one, one_mul]
    rwa [hunit] at hmul
  have hjet : ∀ k : ℕ, X (i, k) - C (↑hc.unit⁻¹ : R) * (⇑(differentialDeriv R ι))^[k] G ∈ J := by
    intro k
    have hk := hJ.iterate_mem hbase k
    have hsub : ∀ m : ℕ, ∀ P Q : MvPolynomial (ι × ℕ) R,
        (⇑(differentialDeriv R ι))^[m] (P - Q) =
          (⇑(differentialDeriv R ι))^[m] P - (⇑(differentialDeriv R ι))^[m] Q := fun m P Q ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, map_sub, Function.iterate_succ_apply',
          Function.iterate_succ_apply']
    rw [hsub k, iterate_differentialDeriv_X, Nat.zero_add, iterate_differentialDeriv_C_mul'] at hk
    exact hk
  rw [← Ideal.Quotient.eq]
  change (Ideal.Quotient.mk J) F =
    ((Ideal.Quotient.mk J).comp (elimJetHom i c hc G).toRingHom) F
  refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun r ↦ by simp) fun ⟨j, k⟩ ↦ ?_) F
  by_cases hji : j = i
  · subst hji; simpa [RingHom.comp_apply] using Ideal.Quotient.eq.mpr (hjet k)
  · simp [RingHom.comp_apply, elimJetHom_X_of_ne hji]

/-- Differential evaluation invariance for `elimJetHom`: any differential `R`-algebra evaluation
annihilating `C c * X (i, 0) - G` assigns the same value to `elimJetHom i c hc G F` and `F`. -/
theorem differentialAeval_elimJetHom {B : Type*} [CommRing B] [Algebra R B]
    (DB : Derivation R B B) {φ : ι → B} {i : ι} {c : R} (hc : IsUnit c)
    {G : MvPolynomial (ι × ℕ) R}
    (h0 : differentialAeval DB φ (C c * X (i, 0) - G) = 0) (F : MvPolynomial (ι × ℕ) R) :
    differentialAeval DB φ (elimJetHom i c hc G F) = differentialAeval DB φ F := by
  have hle : Ideal.differentialSpan (differentialDeriv R ι) {C c * X (i, 0) - G} ≤
      vanishingDifferentialIdeal DB φ := by
    rw [differentialSpan_le_vanishingDifferentialIdeal_iff, Set.singleton_subset_iff]
    exact mem_vanishingDifferentialIdeal_iff.mpr h0
  have hmem := hle (sub_elimJetHom_mem_differentialSpan i c hc G F)
  rw [mem_vanishingDifferentialIdeal_iff, map_sub] at hmem
  exact (sub_eq_zero.mp hmem).symm

end LinearJetElimination

end Papers.arxiv_2609_16442

end
