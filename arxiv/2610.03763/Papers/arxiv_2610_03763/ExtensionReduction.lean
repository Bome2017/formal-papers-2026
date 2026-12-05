module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Arc-disjoint Hamiltonian
   paths in Cayley digraphs with a normal difference subgroup", arXiv:2610.03763 (v1),
   https://arxiv.org/abs/2610.03763v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03763.CutRealization

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Exact Cut Reduction and Concrete Group Realizations

This module completes the terminal-coset reduction for prescribed nonterminal coset choices and
constructs explicit group realizations for all consistent parameter tuples `(q, g, r, t)` and
abelian parameter triples `(q, B, u)`:

1. **Exact reduction for fixed choices** (`hasPrescribedExtension_iff_setDist_le_one`):
   necessity and sufficiency characterizing extendability via `setDist (cutSpectrum q A) ... ≤ 1`,
   together with distinctness of first paths for distinct subsets
   (`ne_of_prescribedCosetExtension_ne`).
2. **Concrete group realizations**:
   explicit metacyclic/semidirect extension `CyclicExtension` realizing arbitrary consistent
   parameters `(q, g, r, t)` and finite abelian realization of arbitrary `(q, B, u)`
   (`exists_abelian_group_prescribed_realization`).

## Main declarations

* `Papers.arxiv_2610_03763.exists_prescribedCosetExtension_of_setDist_le_one`
* `Papers.arxiv_2610_03763.hasPrescribedExtension_iff_setDist_le_one`
* `Papers.arxiv_2610_03763.ne_of_prescribedCosetExtension_ne`
* `Papers.arxiv_2610_03763.CyclicExtension`
* `Papers.arxiv_2610_03763.CyclicExtension.genA`, `Papers.arxiv_2610_03763.CyclicExtension.genB`
* `Papers.arxiv_2610_03763.exists_abelian_group_prescribed_realization`

## Source correspondence

`main.tex` (`arXiv:2610.03763v1`):
* `\label{lem:realization}`, `\label{eq:fixed-reduction}`:
  `exists_prescribedCosetExtension_of_setDist_le_one`, `hasPrescribedExtension_iff_setDist_le_one`.
* Counting distinct paths (Section `\label{sec:failure}`): `ne_of_prescribedCosetExtension_ne`.
* Concrete constructions: `CyclicExtension`, `exists_abelian_group_prescribed_realization`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Papers.arxiv_2610_03763

/-! ### Section 1: Exact Reduction for Fixed Coset Choices -/

section FixedReduction

/-- Sufficiency of spectral distance at most `1` for prescribed coset extension. -/
theorem exists_prescribedCosetExtension_of_setDist_le_one {G : Type*} [Group G] [Fintype G]
    {a b : G} (hab : a ≠ b) [(diffSubgroup a b).Normal]
    (hgen : Subgroup.closure {a, b} = ⊤) (hg : 2 ≤ (diffSubgroup a b).index)
    (E : Finset ℕ)
    (hd : setDist
      (cutSpectrum (orderOf (b * a⁻¹))
        (returnResidue (orderOf (b * a⁻¹)) (coordR a b) (coordT a b)
          (E ∩ Finset.Ico 1 (diffSubgroup a b).index)))
      (cutSpectrum (orderOf (b * a⁻¹))
        (returnResidue (orderOf (b * a⁻¹)) (coordR a b) (coordT a b)
            (E ∩ Finset.Ico 1 (diffSubgroup a b).index) -
          stateB (orderOf (b * a⁻¹)) (diffSubgroup a b).index (coordR a b) (coordT a b))) ≤ 1) :
    HasPrescribedExtension a b E := by
  set q := orderOf (b * a⁻¹)
  set A := returnResidue q (coordR a b) (coordT a b)
    (E ∩ Finset.Ico 1 (diffSubgroup a b).index)
  set B := stateB q (diffSubgroup a b).index (coordR a b) (coordT a b)
  obtain ⟨s, hs, v, hv, hEq⟩ :=
    exists_mem_natDist_eq_setDist (nonempty_cutSpectrum q A) (nonempty_cutSpectrum q (A - B))
  obtain ⟨P₀, P₁, hExt, _⟩ :=
    exists_prescribedCosetExtension_of_cutSpectrum hab hgen hg E hs hv (hEq ▸ hd)
  exact ⟨P₀, P₁, hExt⟩

private lemma leftMul_preserves_prescribedCosetExtension {G : Type*} [Group G] [Fintype G]
    {a b : G} [(diffSubgroup a b).Normal] {E : Finset ℕ} {P₀ P₁ : List G}
    (hExt : PrescribedCosetExtension a b E P₀ P₁) {y₀ : G} (hy₀ : y₀ ∈ diffSubgroup a b) :
    let φ := Digraph.cayleyLeftMulIso G {a, b} y₀⁻¹
    PrescribedCosetExtension a b E (P₀.map φ) (P₁.map φ) ∧
      (P₀.map φ).getLast? = Option.map (fun x ↦ y₀⁻¹ * x) P₀.getLast? := by
  intro φ
  obtain ⟨hP, ⟨τ₀, hτ₀, hlast₀⟩, ⟨τ₁, hτ₁, hlast₁⟩, hcos⟩ := hExt
  refine ⟨⟨hP.map_iso φ, ⟨y₀⁻¹ * τ₀, (diffSubgroup a b).mul_mem ((diffSubgroup a b).inv_mem hy₀)
      hτ₀, ?_⟩,
    ⟨y₀⁻¹ * τ₁, (diffSubgroup a b).mul_mem ((diffSubgroup a b).inv_mem hy₀) hτ₁, ?_⟩, ?_⟩,
    by rw [List.getLast?_map]; rfl⟩
  · rw [List.getLast?_map, hlast₀, Option.map_some]; rfl
  · rw [List.getLast?_map, hlast₁, Option.map_some]; rfl
  · intro j hj1 hjg y hy
    obtain ⟨h, hh, rfl⟩ := Set.mem_smul_set.mp hy
    have hy' : y₀ * (a ^ j • h) ∈ a ^ j • (diffSubgroup a b : Set G) := by
      rw [Set.mem_smul_set]
      have hconj : (a ^ j)⁻¹ * y₀ * a ^ j ∈ diffSubgroup a b :=
        ‹(diffSubgroup a b).Normal›.conj_mem' y₀ hy₀ (a ^ j)
      refine ⟨(a ^ j)⁻¹ * y₀ * a ^ j * h, (diffSubgroup a b).mul_mem hconj hh, ?_⟩
      change a ^ j * ((a ^ j)⁻¹ * y₀ * a ^ j * h) = y₀ * (a ^ j * h)
      group
    have hc := hcos j hj1 hjg (y₀ * (a ^ j • h)) hy'
    have hmap : ∀ (P : List G) (c : G),
        (y₀ * (a ^ j • h), (y₀ * (a ^ j • h)) * c) ∈ pathArcSet P →
        (a ^ j • h, (a ^ j • h) * c) ∈ pathArcSet (P.map φ) := fun P c hmem ↦ by
      rw [pathArcSet_map]
      refine ⟨_, hmem, Prod.ext ?_ ?_⟩ <;> simp [φ, mul_assoc]
    by_cases hjE : j ∈ E
    · simp only [hjE, ↓reduceIte] at hc ⊢
      exact ⟨hmap P₀ b hc.1, hmap P₁ a hc.2⟩
    · simp only [hjE, ↓reduceIte] at hc ⊢
      exact ⟨hmap P₀ a hc.1, hmap P₁ b hc.2⟩

private lemma cosetZero_return_step {G : Type*} [Group G] [Fintype G] {a b : G}
    [(diffSubgroup a b).Normal] (hgen : Subgroup.closure {a, b} = ⊤)
    (hg : 2 ≤ (diffSubgroup a b).index) {P : List G}
    (hP : IsSpanningDirectedPath (Digraph.cayley G {a, b}) P)
    {h : ZMod (orderOf (b * a⁻¹))}
    (hlast : P.getLast hP.ne_nil = (b * a⁻¹) ^ h.val) (useB : ℕ → Bool)
    (hnt : ∀ j : ℕ, 1 ≤ j → j < (diffSubgroup a b).index →
      ∀ y ∈ a ^ j • (diffSubgroup a b : Set G),
        (y, y * (if useB j then b else a)) ∈ pathArcSet P)
    {z : ZMod (orderOf (b * a⁻¹))} (hzh : z ≠ h) {c : Bool}
    (hc : (coordEquiv a b hgen (z, ⟨0, NeZero.pos _⟩),
        coordEquiv a b hgen (z, ⟨0, NeZero.pos _⟩) * (if c then b else a)) ∈ pathArcSet P)
    {k : ℕ} (hk : k < P.length)
    (hPk : P[k] = coordEquiv a b hgen (z, ⟨0, NeZero.pos _⟩)) :
    ∃ hkg : k + (diffSubgroup a b).index < P.length,
      P[k + (diffSubgroup a b).index] = coordEquiv a b hgen
        (z + (coordT a b + ∑ j ∈ Finset.Ico 1 (diffSubgroup a b).index,
            if useB j then coordR a b ^ j else 0) + (if c then 1 else 0),
          ⟨0, NeZero.pos _⟩) := by
  let g := (diffSubgroup a b).index
  have hstep : ∀ (m : ℕ), 1 ≤ m → m ≤ g →
      ∃ hkm : k + m < P.length,
        P[k + m] = coordEquiv a b hgen
          (z + (if c then 1 else 0) +
              (∑ j ∈ Finset.Ico 1 m, if useB j then coordR a b ^ j else 0) +
              (if m = g then coordT a b else 0),
            ⟨m % g, Nat.mod_lt _ (NeZero.pos _)⟩) := by
    intro m hm1 hmg
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · have hne_last : P[k] ≠ P.getLast hP.ne_nil := by
          rw [hPk, hlast]
          intro hEq
          have hEq' : coordEquiv a b hgen (z, ⟨0, NeZero.pos _⟩) =
              coordEquiv a b hgen (h, ⟨0, NeZero.pos _⟩) :=
            hEq.trans (by rw [coordEquiv_apply, Fin.val_mk, pow_zero, mul_one])
          exact hzh (congrArg Prod.fst ((coordEquiv a b hgen).injective hEq'))
        obtain ⟨y, hy⟩ := exists_mem_pathArcSet_of_ne_getLast hP.ne_nil
          (List.getElem_mem hk) hne_last
        have hlt_len : k + 1 < P.length := by
          by_contra hge
          have hkeq : k = P.length - 1 := by omega
          apply hne_last
          subst hkeq
          exact (List.getLast_eq_getElem hP.ne_nil).symm
        have harc : (P[k], P[k + 1]) ∈ pathArcSet P :=
          mem_pathArcSet_iff_exists_getElem.mpr ⟨k, hlt_len, rfl, rfl⟩
        have hsucc : P[k + 1] = coordEquiv a b hgen (z, ⟨0, NeZero.pos _⟩) *
            (if c then b else a) := by
          rw [eq_of_mem_pathArcSet_left hP.nodup harc (hPk ▸ hc), hPk]
        refine ⟨hlt_len, ?_⟩
        rw [hsucc]
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte, coordEquiv_mul_a]
          congr 1; refine Prod.ext ?_ (Fin.ext (by simp [g]))
          have h0g : (0 : ℕ) ≠ (diffSubgroup a b).index - 1 := by omega
          simp only [h0g, ↓reduceIte, Finset.Ico_self, Finset.sum_empty,
            show (1 : ℕ) ≠ g by omega, add_zero]
        · simp only [↓reduceIte, coordEquiv_mul_b]
          congr 1; refine Prod.ext ?_ (Fin.ext (by simp [g]))
          have h0g : (0 : ℕ) ≠ (diffSubgroup a b).index - 1 := by omega
          simp only [h0g, ↓reduceIte, Finset.Ico_self, Finset.sum_empty,
            show (1 : ℕ) ≠ g by omega, add_zero, pow_zero]
      · have hm_lt : m < g := by omega
        obtain ⟨hkm, hPm⟩ := ih (by omega) hm_lt.le
        have hne_last : P[k + m] ≠ P.getLast hP.ne_nil := by
          intro hEq
          have hmem : P[k + m] ∈ diffSubgroup a b := by
            rw [hEq, hlast]; exact Subgroup.npow_mem_zpowers _ _
          rw [hPm, coordEquiv_mem_diffSubgroup_iff] at hmem
          simp only [Nat.mod_eq_of_lt hm_lt] at hmem
          omega
        have hk1 : k + (m + 1) < P.length := by
          by_contra hge
          have hkeq : k + m = P.length - 1 := by omega
          apply hne_last
          have hlast_eq : P[P.length - 1]'(by omega) = P.getLast hP.ne_nil :=
            (List.getLast_eq_getElem hP.ne_nil).symm
          rw [← hlast_eq]
          congr 1
        have harc : (P[k + m], P[k + (m + 1)]) ∈ pathArcSet P :=
          mem_pathArcSet_iff_exists_getElem.mpr ⟨k + m, hk1, rfl, rfl⟩
        have hcos_mem : P[k + m] ∈ a ^ m • (diffSubgroup a b : Set G) := by
          rw [hPm, coordEquiv_mem_pow_smul_iff _ _ hgen hm_lt]
          simp [Nat.mod_eq_of_lt hm_lt]
        have hsucc : P[k + (m + 1)] = P[k + m] * (if useB m then b else a) :=
          eq_of_mem_pathArcSet_left hP.nodup harc (hnt m (by omega) hm_lt _ hcos_mem)
        refine ⟨hk1, ?_⟩
        rw [hsucc, hPm]
        have hsum_succ : ∑ j ∈ Finset.Ico 1 (m + 1), (if useB j then coordR a b ^ j else 0) =
            (∑ j ∈ Finset.Ico 1 m, if useB j then coordR a b ^ j else 0) +
              (if useB m then coordR a b ^ m else 0) :=
          Finset.sum_Ico_succ_top (by omega) _
        have hlast_eq : (if m = g - 1 then coordT a b else 0) =
            (if m + 1 = g then coordT a b else 0) := by
          by_cases hm_eq : m + 1 = g <;>
            simp [hm_eq, show (m = g - 1) ↔ (m + 1 = g) by omega]
        by_cases hub : useB m
        · simp only [hub, ↓reduceIte, coordEquiv_mul_b, Nat.mod_eq_of_lt hm_lt]
          congr 1; refine Prod.ext ?_ (Fin.ext (by simp [g]))
          rw [hsum_succ, hlast_eq]
          simp [hub, show m ≠ g by omega]; ring
        · simp only [hub, Bool.false_eq_true, ↓reduceIte, coordEquiv_mul_a,
            Nat.mod_eq_of_lt hm_lt]
          congr 1; refine Prod.ext ?_ (Fin.ext (by simp [g]))
          rw [hsum_succ, hlast_eq]
          simp [hub, show m ≠ g by omega]
  obtain ⟨hkg, hPkg⟩ := hstep g (by omega) le_rfl
  refine ⟨hkg, ?_⟩
  rw [hPkg]
  congr 1; refine Prod.ext ?_ (Fin.ext (by simp [g]))
  simp [g]; ring

private lemma orbitCount_eq_one_of_return {G : Type*} [Group G] [Fintype G] {a b : G}
    [(diffSubgroup a b).Normal] (hgen : Subgroup.closure {a, b} = ⊤)
    (hg : 2 ≤ (diffSubgroup a b).index) {P : List G}
    (hP : IsSpanningDirectedPath (Digraph.cayley G {a, b}) P)
    (h : ZMod (orderOf (b * a⁻¹))) (Q : Equiv.Perm (ZMod (orderOf (b * a⁻¹))))
    (hstep : ∀ z : ZMod (orderOf (b * a⁻¹)), z ≠ h →
      ∀ (k : ℕ) (hk : k < P.length), P[k] = coordEquiv a b hgen (z, ⟨0, NeZero.pos _⟩) →
        ∃ hk' : k + (diffSubgroup a b).index < P.length,
          P[k + (diffSubgroup a b).index] = coordEquiv a b hgen (Q z, ⟨0, NeZero.pos _⟩)) :
    TauCeti.orbitCount Q = 1 := by
  have hreach : ∀ d : ℕ, ∀ z : ZMod (orderOf (b * a⁻¹)), ∀ (k : ℕ) (hk : k < P.length),
      P.length - k ≤ d → P[k] = coordEquiv a b hgen (z, ⟨0, NeZero.pos _⟩) →
      ∃ n : ℕ, (Q ^ n) z = h := by
    intro d
    induction d with
    | zero => intro z k hk hd _; omega
    | succ d ih =>
      intro z k hk hd hPk
      by_cases hzh : z = h
      · exact ⟨0, by simp [hzh]⟩
      · obtain ⟨hk', hPk'⟩ := hstep z hzh k hk hPk
        obtain ⟨n, hn⟩ := ih (Q z) (k + (diffSubgroup a b).index) hk' (by omega) hPk'
        exact ⟨n + 1, by rw [pow_succ, Equiv.Perm.mul_apply, hn]⟩
  refine TauCeti.orbitCount_eq_one_of_forall_sameCycle fun x y ↦ ?_
  have hsc : ∀ z : ZMod (orderOf (b * a⁻¹)), Q.SameCycle z h := fun z ↦ by
    obtain ⟨k, hk, hPk⟩ := List.mem_iff_getElem.mp
      (mem_of_isSpanningDirectedPath hP (coordEquiv a b hgen (z, ⟨0, NeZero.pos _⟩)))
    obtain ⟨n, hn⟩ := hreach (P.length - k) z k hk le_rfl hPk
    exact ⟨(n : ℤ), by simpa [zpow_natCast] using hn⟩
  exact (hsc x).trans (hsc y).symm

/-- Necessity of spectral distance at most `1` for prescribed coset extension. -/
theorem setDist_cutSpectrum_le_one_of_prescribedCosetExtension {G : Type*} [Group G] [Fintype G]
    {a b : G} (hab : a ≠ b) [(diffSubgroup a b).Normal]
    (hgen : Subgroup.closure {a, b} = ⊤) (hg : 2 ≤ (diffSubgroup a b).index)
    {E : Finset ℕ} (hExt : HasPrescribedExtension a b E) :
    setDist
      (cutSpectrum (orderOf (b * a⁻¹))
        (returnResidue (orderOf (b * a⁻¹)) (coordR a b) (coordT a b)
          (E ∩ Finset.Ico 1 (diffSubgroup a b).index)))
      (cutSpectrum (orderOf (b * a⁻¹))
        (returnResidue (orderOf (b * a⁻¹)) (coordR a b) (coordT a b)
            (E ∩ Finset.Ico 1 (diffSubgroup a b).index) -
          stateB (orderOf (b * a⁻¹)) (diffSubgroup a b).index (coordR a b) (coordT a b))) ≤ 1 := by
  classical
  set q := orderOf (b * a⁻¹)
  set g := (diffSubgroup a b).index
  set r := coordR a b
  set t := coordT a b
  set E' := E ∩ Finset.Ico 1 g
  set A := returnResidue q r t E'
  set B := stateB q g r t
  set C := A - B
  have hq2 : 2 ≤ q := two_le_orderOf_diff hab
  have hfact : Fact (1 < q) := ⟨hq2⟩
  obtain ⟨P₀', P₁', hExt'⟩ := hExt
  obtain ⟨y₀, hy₀, hlast₀'⟩ := hExt'.2.1
  obtain ⟨hExt₀, hlast₀_map⟩ := leftMul_preserves_prescribedCosetExtension hExt' hy₀
  set P₀ := P₀'.map (Digraph.cayleyLeftMulIso G {a, b} y₀⁻¹)
  set P₁ := P₁'.map (Digraph.cayleyLeftMulIso G {a, b} y₀⁻¹)
  have hP₀ := hExt₀.1.1
  have hP₁ := hExt₀.1.2.1
  have hdisj := hExt₀.1.2.2
  have hlast₀ : P₀.getLast? = some 1 := by
    rw [hlast₀_map, hlast₀', Option.map_some, inv_mul_cancel]
  have hlast₀_val : P₀.getLast hP₀.ne_nil = (b * a⁻¹) ^ (0 : ZMod q).val := by
    rw [← Option.some_inj, ← List.getLast?_eq_some_getLast hP₀.ne_nil, hlast₀, ZMod.val_zero,
      pow_zero]
  obtain ⟨y₁, hy₁, hlast₁⟩ := hExt₀.2.2.1
  obtain ⟨h, hh_pow, _⟩ := existsUnique_zmod_pow_eq (b * a⁻¹) hy₁
  have hlast₁_val : P₁.getLast hP₁.ne_nil = (b * a⁻¹) ^ h.val := by
    rw [← Option.some_inj, ← List.getLast?_eq_some_getLast hP₁.ne_nil, hlast₁, hh_pow]
  obtain ⟨s, hs1, hsq, ha₀, hb₀⟩ := arc_forcing_terminal_coset hab hP₀
  have hlast₀_one : P₀.getLast hP₀.ne_nil = 1 := by simpa using hlast₀_val
  let useB₀ : ℕ → Bool := fun j ↦ decide (j ∈ E)
  let useB₁ : ℕ → Bool := fun j ↦ decide (j ∉ E)
  have hS₀ : t + ∑ j ∈ Finset.Ico 1 g, (if useB₀ j then r ^ j else 0) = A := by
    have hsum : ∑ j ∈ Finset.Ico 1 g, (if useB₀ j then r ^ j else 0) = ∑ j ∈ E', r ^ j := by
      rw [← Finset.sum_filter]; congr 1; ext j; simp [useB₀, E', and_comm]
    rw [hsum]; dsimp [A]; rw [returnResidue_def]
  have hS₁ : t + ∑ j ∈ Finset.Ico 1 g, (if useB₁ j then r ^ j else 0) = -C - 1 := by
    have hsum : ∑ j ∈ Finset.Ico 1 g, (if useB₁ j then r ^ j else 0) =
        ∑ j ∈ Finset.Ico 1 g \ E', r ^ j := by
      rw [← Finset.sum_filter]; congr 1; ext j; simp [useB₁, E']
    have hadd := returnResidue_add_sdiff (q := q) (by omega : 1 ≤ g) r t
      (Finset.inter_subset_right : E' ⊆ Finset.Ico 1 g)
    rw [returnResidue_def, returnResidue_def] at hadd
    rw [hsum]; dsimp [C, A, B]; rw [returnResidue_def]; linear_combination hadd
  have hnt₀ : ∀ j : ℕ, 1 ≤ j → j < g → ∀ y ∈ a ^ j • (diffSubgroup a b : Set G),
      (y, y * (if useB₀ j then b else a)) ∈ pathArcSet P₀ := fun j hj1 hjg y hy ↦ by
    have hc := hExt₀.2.2.2 j hj1 hjg y hy
    by_cases hjE : j ∈ E <;> simp [useB₀, hjE] at hc ⊢ <;> tauto
  have hnt₁ : ∀ j : ℕ, 1 ≤ j → j < g → ∀ y ∈ a ^ j • (diffSubgroup a b : Set G),
      (y, y * (if useB₁ j then b else a)) ∈ pathArcSet P₁ := fun j hj1 hjg y hy ↦ by
    have hc := hExt₀.2.2.2 j hj1 hjg y hy
    by_cases hjE : j ∈ E <;> simp [useB₁, hjE] at hc ⊢ <;> tauto
  have hP₀_arc : ∀ z : ZMod q, z ≠ 0 →
      (coordEquiv a b hgen (z, ⟨0, NeZero.pos _⟩),
        coordEquiv a b hgen (z, ⟨0, NeZero.pos _⟩) *
          (if decide (¬ z.val < s) then b else a)) ∈ pathArcSet P₀ := by
    intro z hz0
    have hzpos : 1 ≤ z.val := Nat.pos_of_ne_zero fun h0 ↦ hz0 ((ZMod.val_eq_zero z).mp h0)
    have hzq : z.val < q := ZMod.val_lt z
    have hce : coordEquiv a b hgen (z, ⟨0, NeZero.pos _⟩) =
        P₀.getLast hP₀.ne_nil * (b * a⁻¹) ^ z.val := by
      rw [hlast₀_one, one_mul, coordEquiv_apply, Fin.val_mk, pow_zero, mul_one]
    rw [hce]
    by_cases hlt : z.val < s
    · simp only [hlt, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ha₀ z.val hzpos hlt
    · simp only [hlt, not_false_eq_true, decide_true, ↓reduceIte]
      exact hb₀ z.val (Nat.not_lt.mp hlt) hzq
  have hs_orb : TauCeti.orbitCount (cutClosure q A s) = 1 := by
    refine orbitCount_eq_one_of_return hgen hg hP₀ 0 (cutClosure q A s) fun z hz0 k hk hPk ↦ ?_
    obtain ⟨hk', hPk'⟩ := cosetZero_return_step hgen hg hP₀ hlast₀_val useB₀ hnt₀ hz0
      (hP₀_arc z hz0) hk hPk
    refine ⟨hk', ?_⟩
    rw [hPk', hS₀]
    congr 1; refine Prod.ext ?_ rfl
    have hmap := cutMap_eq_some_cutClosure A hs1 hsq hz0
    by_cases hlt : z.val < s
    · rw [cutMap_of_ne_zero_of_val_lt hz0 hlt] at hmap
      simp only [hlt, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact Option.some.inj hmap
    · rw [cutMap_of_ne_zero_of_le_val hz0 (Nat.not_lt.mp hlt)] at hmap
      simp only [hlt, not_false_eq_true, decide_true, ↓reduceIte]
      exact Option.some.inj hmap
  have hs_mem : s ∈ cutSpectrum q A := mem_cutSpectrum_iff.mpr ⟨hs1, hsq, hs_orb⟩
  have hP₁_arc_nz : ∀ z : ZMod q, z ≠ 0 → z ≠ h →
      (coordEquiv a b hgen (z, ⟨0, NeZero.pos _⟩),
        coordEquiv a b hgen (z, ⟨0, NeZero.pos _⟩) *
          (if decide (z.val < s) then b else a)) ∈ pathArcSet P₁ := by
    intro z hz0 hzh
    have hne_last : coordEquiv a b hgen (z, ⟨0, NeZero.pos _⟩) ≠ P₁.getLast hP₁.ne_nil := by
      rw [hlast₁_val]
      intro hEq
      have hEq' : coordEquiv a b hgen (z, ⟨0, NeZero.pos _⟩) =
          coordEquiv a b hgen (h, ⟨0, NeZero.pos _⟩) :=
        hEq.trans (by rw [coordEquiv_apply, Fin.val_mk, pow_zero, mul_one])
      exact hzh (congrArg Prod.fst ((coordEquiv a b hgen).injective hEq'))
    have hchoice := mem_pathArcSet_cayley_pair_or hP₁ hne_last
    have harc₀ := hP₀_arc z hz0
    by_cases hlt : z.val < s
    · simp only [hlt, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at harc₀
      simp only [hlt, decide_true, ↓reduceIte]
      exact hchoice.resolve_left fun ha ↦ Set.disjoint_left.mp hdisj harc₀ ha
    · simp only [hlt, not_false_eq_true, decide_true, ↓reduceIte] at harc₀
      simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hchoice.resolve_right fun hb ↦ Set.disjoint_left.mp hdisj harc₀ hb
  have hconflict : ∀ z : ZMod q,
      (coordEquiv a b hgen (z, ⟨0, NeZero.pos _⟩),
        coordEquiv a b hgen (z, ⟨0, NeZero.pos _⟩) * b) ∈ pathArcSet P₁ →
      (coordEquiv a b hgen (z + 1, ⟨0, NeZero.pos _⟩),
        coordEquiv a b hgen (z + 1, ⟨0, NeZero.pos _⟩) * a) ∈ pathArcSet P₁ → False := by
    intro z hb ha
    have hsame : coordEquiv a b hgen (z, ⟨0, NeZero.pos _⟩) * b =
        coordEquiv a b hgen (z + 1, ⟨0, NeZero.pos _⟩) * a := by
      rw [coordEquiv_mul_b, coordEquiv_mul_a]
      congr 1; refine Prod.ext ?_ rfl
      have h0g : (0 : ℕ) ≠ (diffSubgroup a b).index - 1 := by dsimp [g] at hg; omega
      simp only [h0g, ↓reduceIte, pow_zero, add_zero]
    rw [← hsame] at ha
    have heq := eq_of_mem_pathArcSet_right hP₁.nodup hb ha
    have hz_eq := congrArg Prod.fst ((coordEquiv a b hgen).injective heq)
    dsimp only at hz_eq
    have h01 : (0 : ZMod q) = 1 := by linear_combination hz_eq
    exact one_ne_zero h01.symm
  let b0 : Bool :=
    decide ((coordEquiv a b hgen (0, ⟨0, NeZero.pos _⟩),
      coordEquiv a b hgen (0, ⟨0, NeZero.pos _⟩) * b) ∈ pathArcSet P₁)
  have hb0_spec : h ≠ 0 →
      (coordEquiv a b hgen (0, ⟨0, NeZero.pos _⟩),
        coordEquiv a b hgen (0, ⟨0, NeZero.pos _⟩) * (if b0 then b else a)) ∈ pathArcSet P₁ := by
    intro hh0
    have hne : coordEquiv a b hgen (0, ⟨0, NeZero.pos _⟩) ≠ P₁.getLast hP₁.ne_nil := by
      rw [hlast₁_val]; intro hEq
      have hEq' : coordEquiv a b hgen (0, ⟨0, NeZero.pos _⟩) =
          coordEquiv a b hgen (h, ⟨0, NeZero.pos _⟩) :=
        hEq.trans (by rw [coordEquiv_apply, Fin.val_mk, pow_zero, mul_one])
      exact hh0 (congrArg Prod.fst ((coordEquiv a b hgen).injective hEq')).symm
    rcases mem_pathArcSet_cayley_pair_or hP₁ hne with ha | hb
    · by_cases hb_mem : (coordEquiv a b hgen (0, ⟨0, NeZero.pos _⟩),
          coordEquiv a b hgen (0, ⟨0, NeZero.pos _⟩) * b) ∈ pathArcSet P₁
      · exact absurd ⟨ha, hb_mem⟩ (not_both_mem_pathArcSet_cayley hab hP₁.nodup _)
      · have hb0f : b0 = false := decide_eq_false hb_mem
        rw [hb0f]; exact ha
    · have hb0t : b0 = true := decide_eq_true hb
      rw [hb0t]; exact hb
  have hm1_val : (-1 : ZMod q).val = q - 1 := by
    have : NeZero (1 : ZMod q) := ⟨one_ne_zero⟩
    rw [ZMod.val_neg_of_ne_zero (1 : ZMod q), ZMod.val_one]
  have hh_cases : (1 < s → s < q → h = ((s - 1 : ℕ) : ZMod q) ∨ h = (s : ZMod q)) ∧
      (s = 1 → h ≠ 0 → b0 = true → h = 1) ∧
      (s = q → h ≠ 0 → b0 = false → h = -1) := by
    refine ⟨fun hs1' hsq' ↦ ?_, fun hs1' hh0 hb0t ↦ ?_, fun hsq' hh0 hb0f ↦ ?_⟩
    · by_contra hnot
      push Not at hnot
      have hsm1_ne0 : ((s - 1 : ℕ) : ZMod q) ≠ 0 := by
        intro h0
        have := (ZMod.val_eq_zero _).mpr h0
        rw [ZMod.val_natCast_of_lt (by omega)] at this
        omega
      have hs_ne0 : (s : ZMod q) ≠ 0 := by
        intro h0
        have := (ZMod.val_eq_zero _).mpr h0
        rw [ZMod.val_natCast_of_lt hsq'] at this
        omega
      have h1 := hP₁_arc_nz ((s - 1 : ℕ) : ZMod q) hsm1_ne0 hnot.1.symm
      have h2 := hP₁_arc_nz (s : ZMod q) hs_ne0 hnot.2.symm
      rw [ZMod.val_natCast_of_lt (by omega)] at h1
      rw [ZMod.val_natCast_of_lt hsq'] at h2
      simp only [show s - 1 < s by omega, decide_true, ↓reduceIte] at h1
      simp only [lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte] at h2
      have hadd : ((s - 1 : ℕ) : ZMod q) + 1 = (s : ZMod q) := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
      rw [← hadd] at h2
      exact hconflict _ h1 h2
    · by_contra hh1
      have h1_ne0 : (1 : ZMod q) ≠ 0 := one_ne_zero
      have h2 := hP₁_arc_nz 1 h1_ne0 (Ne.symm hh1)
      rw [ZMod.val_one, hs1'] at h2
      simp only [lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte] at h2
      have hb1 : (coordEquiv a b hgen (0, ⟨0, NeZero.pos _⟩),
          coordEquiv a b hgen (0, ⟨0, NeZero.pos _⟩) * b) ∈ pathArcSet P₁ :=
        of_decide_eq_true hb0t
      exact hconflict 0 hb1 (by simpa using h2)
    · by_contra hhm1
      have hm1_ne0 : (-1 : ZMod q) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      have h1 := hP₁_arc_nz (-1) hm1_ne0 (Ne.symm hhm1)
      rw [hm1_val, hsq'] at h1
      simp only [show q - 1 < q by omega, decide_true, ↓reduceIte] at h1
      have ha0' := hb0_spec hh0
      simp only [hb0f, Bool.false_eq_true, ↓reduceIte] at ha0'
      exact hconflict (-1) h1 (by simpa using ha0')
  let v : ℕ :=
    if s = 1 then (if h ≠ 0 ∧ b0 = true then 2 else 1)
    else if s = q then (if h ≠ 0 ∧ b0 = false then q - 1 else q)
    else if h = ((s - 1 : ℕ) : ZMod q) then (if b0 = true then s else s - 1)
    else (if b0 = true then s + 1 else s)
  have hv_bounds : 1 ≤ v ∧ v ≤ q ∧ natDist s v ≤ 1 := by
    dsimp [v]
    split_ifs <;> (rw [natDist_def]; omega)
  have hP₁_refl : ∀ x : ZMod q, x ≠ 0 →
      (coordEquiv a b hgen (h - x, ⟨0, NeZero.pos _⟩),
        coordEquiv a b hgen (h - x, ⟨0, NeZero.pos _⟩) *
          (if decide (x.val < v) then b else a)) ∈ pathArcSet P₁ := by
    intro x hx0
    have hxpos : 1 ≤ x.val := Nat.pos_of_ne_zero fun h0 ↦ hx0 ((ZMod.val_eq_zero x).mp h0)
    have hxq : x.val < q := ZMod.val_lt x
    have hzh : h - x ≠ h := fun hEq ↦ hx0 (by linear_combination -hEq)
    by_cases hs1' : s = 1
    · by_cases hcond : h ≠ 0 ∧ b0 = true
      · have hh1 : h = 1 := hh_cases.2.1 hs1' hcond.1 hcond.2
        have hv2 : v = 2 := by simp [v, hs1', hcond]
        rw [hv2]
        by_cases hx1 : x = 1
        · subst hx1; rw [hh1, sub_self, ZMod.val_one]
          simp only [show (1 : ℕ) < 2 by omega, decide_true, ↓reduceIte]
          exact of_decide_eq_true hcond.2
        · have hx_ge2 : 2 ≤ x.val := by
            by_contra hlt
            have hx1' : x.val = 1 := by omega
            exact hx1 (ZMod.val_injective q (hx1'.trans (ZMod.val_one (n := q)).symm))
          have hnz : h - x ≠ 0 := by rw [hh1]; exact sub_ne_zero.mpr (Ne.symm hx1)
          have harc := hP₁_arc_nz (h - x) hnz hzh
          have hz_ge1 : ¬ (h - x).val < 1 := by
            have hzpos : 1 ≤ (h - x).val :=
              Nat.pos_of_ne_zero fun h0 ↦ hnz ((ZMod.val_eq_zero _).mp h0)
            omega
          simp only [hs1', hz_ge1, decide_false, Bool.false_eq_true, ↓reduceIte] at harc
          simpa [show ¬ x.val < 2 by omega] using harc
      · have hv1 : v = 1 := by simp [v, hs1', hcond]
        rw [hv1]
        simp only [show ¬ x.val < 1 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hzx : h - x = 0
        · have hh0 : h ≠ 0 := by rintro rfl; exact hx0 (by simpa using hzx)
          have hb0f : b0 = false := by cases hb : b0 <;> simp_all
          have ha0' := hb0_spec hh0
          simp only [hb0f, Bool.false_eq_true, ↓reduceIte] at ha0'
          simpa [hzx] using ha0'
        · have harc := hP₁_arc_nz (h - x) hzx hzh
          have hzpos : 1 ≤ (h - x).val :=
            Nat.pos_of_ne_zero fun h0 ↦ hzx ((ZMod.val_eq_zero _).mp h0)
          simpa [hs1', show ¬ (h - x).val < 1 by omega] using harc
    · by_cases hsq' : s = q
      · have hq1 : q ≠ 1 := by omega
        by_cases hcond : h ≠ 0 ∧ b0 = false
        · have hhm1 : h = -1 := hh_cases.2.2 hsq' hcond.1 hcond.2
          have hvqm1 : v = q - 1 := by simp [v, hsq', hq1, hcond]
          rw [hvqm1]
          by_cases hxm1 : x = -1
          · have hx_val : x.val = q - 1 := by rw [hxm1, hm1_val]
            have hzx0 : h - x = 0 := by rw [hhm1, hxm1, sub_self]
            rw [hzx0, hx_val]
            simp only [lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
            have ha0' := hb0_spec hcond.1
            simpa [hcond.2] using ha0'
          · have hx_lt : x.val < q - 1 := by
              by_contra hge
              have hx_eq : x.val = q - 1 := by omega
              exact hxm1 (ZMod.val_injective q (hx_eq.trans hm1_val.symm))
            have hzx : h - x ≠ 0 := by rw [hhm1]; exact sub_ne_zero.mpr (Ne.symm hxm1)
            have harc := hP₁_arc_nz (h - x) hzx hzh
            have hz_lt : (h - x).val < q := ZMod.val_lt _
            simpa [hsq', hz_lt, hx_lt] using harc
        · have hvq : v = q := by simp [v, hsq', hq1, hcond]
          rw [hvq]
          simp only [hxq, decide_true, ↓reduceIte]
          by_cases hzx : h - x = 0
          · have hh0 : h ≠ 0 := by rintro rfl; exact hx0 (by simpa using hzx)
            have hb0t : b0 = true := by cases hb : b0 <;> simp_all
            simpa [hzx] using of_decide_eq_true hb0t
          · have harc := hP₁_arc_nz (h - x) hzx hzh
            have hz_lt : (h - x).val < q := ZMod.val_lt _
            simp only [hsq', hz_lt, decide_true, ↓reduceIte] at harc
            exact harc
      · have hs_mid1 : 1 < s := by omega
        have hs_midq : s < q := by omega
        rcases hh_cases.1 hs_mid1 hs_midq with hh_eq | hh_eq
        · have hv_if : v = if b0 = true then s else s - 1 := by simp [v, hs1', hsq', hh_eq]
          rw [hv_if]
          by_cases hzx : h - x = 0
          · have hh0 : h ≠ 0 := by
              rw [hh_eq]; intro h0
              have := (ZMod.val_eq_zero _).mpr h0
              rw [ZMod.val_natCast_of_lt (by omega)] at this; omega
            have hx_val : x.val = s - 1 := by
              have hxe : x = ((s - 1 : ℕ) : ZMod q) := by linear_combination -hzx + hh_eq
              rw [hxe, ZMod.val_natCast_of_lt (by omega)]
            rw [hzx]
            have hb_spec := hb0_spec hh0
            cases hb : b0
            · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hb_spec ⊢
              simp only [hx_val, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact hb_spec
            · simp only [hb, ↓reduceIte] at hb_spec ⊢
              simp only [hx_val, show s - 1 < s by omega, decide_true, ↓reduceIte]
              exact hb_spec
          · have hlt_iff : (h - x).val < s ↔ x.val < (if b0 = true then s else s - 1) := by
              have hx_ne : x.val ≠ s - 1 := fun hEq ↦ hzx (by
                have hxe : x = ((s - 1 : ℕ) : ZMod q) :=
                  ZMod.val_injective q (hEq.trans (ZMod.val_natCast_of_lt (by omega)).symm)
                rw [hh_eq, hxe, sub_self])
              rw [hh_eq, val_natCast_sub (by omega : s - 1 < q) hx0]
              cases b0 <;> split_ifs <;> omega
            have harc := hP₁_arc_nz (h - x) hzx hzh
            simpa [hlt_iff] using harc
        · have hne_sm1 : h ≠ ((s - 1 : ℕ) : ZMod q) := by
            rw [hh_eq]; intro hEq
            have hadd : ((s - 1 : ℕ) : ZMod q) + 1 = (s : ZMod q) := by
              rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
            have h10 : (1 : ZMod q) = 0 := by linear_combination hEq + hadd
            exact one_ne_zero h10
          have hv_if : v = if b0 = true then s + 1 else s := by simp [v, hs1', hsq', hne_sm1]
          rw [hv_if]
          by_cases hzx : h - x = 0
          · have hh0 : h ≠ 0 := by
              rw [hh_eq]; intro h0
              have := (ZMod.val_eq_zero _).mpr h0
              rw [ZMod.val_natCast_of_lt hs_midq] at this; omega
            have hx_val : x.val = s := by
              have hxe : x = (s : ZMod q) := by linear_combination -hzx + hh_eq
              rw [hxe, ZMod.val_natCast_of_lt hs_midq]
            rw [hzx]
            have hb_spec := hb0_spec hh0
            cases hb : b0
            · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hb_spec ⊢
              simp only [hx_val, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact hb_spec
            · simp only [hb, ↓reduceIte] at hb_spec ⊢
              simp only [hx_val, show s < s + 1 by omega, decide_true, ↓reduceIte]
              exact hb_spec
          · have hlt_iff : (h - x).val < s ↔ x.val < (if b0 = true then s + 1 else s) := by
              have hx_ne : x.val ≠ s := fun hEq ↦ hzx (by
                have hxe : x = (s : ZMod q) :=
                  ZMod.val_injective q (hEq.trans (ZMod.val_natCast_of_lt hs_midq).symm)
                rw [hh_eq, hxe, sub_self])
              rw [hh_eq, val_natCast_sub hs_midq hx0]
              cases b0 <;> split_ifs <;> omega
            have harc := hP₁_arc_nz (h - x) hzx hzh
            simpa [hlt_iff] using harc
  let φ : Equiv.Perm (ZMod q) := ⟨fun x ↦ h - x, fun x ↦ h - x, fun x ↦ by ring, fun x ↦ by ring⟩
  let Q₁ : Equiv.Perm (ZMod q) := φ.trans ((cutClosure q C v).trans φ)
  have hQ₁_orb : TauCeti.orbitCount Q₁ = 1 := by
    refine orbitCount_eq_one_of_return hgen hg hP₁ h Q₁ fun z hzh k hk hPk ↦ ?_
    have hx0 : h - z ≠ 0 := sub_ne_zero.mpr hzh.symm
    have hz_eq : h - (h - z) = z := by ring
    have harc := hP₁_refl (h - z) hx0
    rw [hz_eq] at harc
    obtain ⟨hk', hPk'⟩ := cosetZero_return_step hgen hg hP₁ hlast₁_val useB₁ hnt₁ hzh harc hk hPk
    refine ⟨hk', ?_⟩
    rw [hPk', hS₁]
    congr 1; refine Prod.ext ?_ rfl
    have hmap := cutMap_eq_some_cutClosure C hv_bounds.1 hv_bounds.2.1 hx0
    dsimp [Q₁, φ]
    by_cases hlt : (h - z).val < v
    · rw [cutMap_of_ne_zero_of_val_lt hx0 hlt] at hmap
      rw [← Option.some.inj hmap]
      simp only [hlt, decide_true, ↓reduceIte]; ring
    · rw [cutMap_of_ne_zero_of_le_val hx0 (Nat.not_lt.mp hlt)] at hmap
      rw [← Option.some.inj hmap]
      simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; ring
  have hv_orb : TauCeti.orbitCount (cutClosure q C v) = 1 := by
    refine TauCeti.orbitCount_eq_one_of_forall_sameCycle fun x y ↦ ?_
    have hsc := TauCeti.orbitCount_le_one_iff.mp hQ₁_orb.le (φ x) (φ y)
    obtain ⟨n, hn⟩ := hsc
    refine ⟨n, ?_⟩
    have hφφ : ∀ w : ZMod q, φ (φ w) = w := fun w ↦ by dsimp [φ]; ring
    have hconj : ∀ k : ℤ, ∀ u : ZMod q, (Q₁ ^ k) (φ u) = φ (((cutClosure q C v) ^ k) u) := by
      intro k
      induction k using Int.induction_on with
      | zero => intro u; simp
      | succ m ih =>
        intro u
        rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, zpow_add, zpow_one, Equiv.Perm.mul_apply,
          Equiv.Perm.mul_apply, ih]
        dsimp [Q₁]; simp [hφφ]
      | pred m ih =>
        intro u
        rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one, zpow_add,
          zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
        apply φ.injective
        change φ (Q₁⁻¹ (φ ((cutClosure q C v ^ (-m : ℤ)) u))) = _
        have hinv : Q₁⁻¹ = φ.trans ((cutClosure q C v)⁻¹.trans φ) := by
          ext w; apply Q₁.injective
          dsimp [Q₁]; simp [hφφ]
        rw [hinv]; simp [hφφ]
    rw [hconj] at hn
    exact φ.injective hn
  have hv_mem : v ∈ cutSpectrum q C :=
    mem_cutSpectrum_iff.mpr ⟨hv_bounds.1, hv_bounds.2.1, hv_orb⟩
  exact (setDist_le_natDist hs_mem hv_mem).trans hv_bounds.2.2

/-- **Exact reduction for fixed choices**: when `[G : H] ≥ 2`, the complementary nonterminal
choices specified by `E` extend to two arc-disjoint Hamiltonian paths with both terminals in
`diffSubgroup a b` iff `setDist (cutSpectrum q A) (cutSpectrum q (A - B)) ≤ 1`. -/
theorem hasPrescribedExtension_iff_setDist_le_one {G : Type*} [Group G] [Fintype G]
    {a b : G} (hab : a ≠ b) [(diffSubgroup a b).Normal]
    (hgen : Subgroup.closure {a, b} = ⊤) (hg : 2 ≤ (diffSubgroup a b).index)
    (E : Finset ℕ) :
    HasPrescribedExtension a b E ↔
      setDist
        (cutSpectrum (orderOf (b * a⁻¹))
          (returnResidue (orderOf (b * a⁻¹)) (coordR a b) (coordT a b)
            (E ∩ Finset.Ico 1 (diffSubgroup a b).index)))
        (cutSpectrum (orderOf (b * a⁻¹))
          (returnResidue (orderOf (b * a⁻¹)) (coordR a b) (coordT a b)
              (E ∩ Finset.Ico 1 (diffSubgroup a b).index) -
            stateB (orderOf (b * a⁻¹)) (diffSubgroup a b).index (coordR a b) (coordT a b))) ≤ 1 :=
  ⟨setDist_cutSpectrum_le_one_of_prescribedCosetExtension hab hgen hg,
    exists_prescribedCosetExtension_of_setDist_le_one hab hgen hg E⟩

/-- Distinct prescribed subsets of `Finset.Ico 1 g` yield distinct first paths. -/
theorem ne_of_prescribedCosetExtension_ne {G : Type*} [Group G] [Fintype G]
    {a b : G} (hab : a ≠ b) {E₁ E₂ : Finset ℕ}
    (hne : E₁ ∩ Finset.Ico 1 (diffSubgroup a b).index ≠
      E₂ ∩ Finset.Ico 1 (diffSubgroup a b).index)
    {P₀ P₁ P₀' P₁' : List G}
    (hExt₁ : PrescribedCosetExtension a b E₁ P₀ P₁)
    (hExt₂ : PrescribedCosetExtension a b E₂ P₀' P₁') :
    P₀ ≠ P₀' := by
  intro hEq
  subst hEq
  have hex : ∃ j ∈ Finset.Ico 1 (diffSubgroup a b).index,
      (j ∈ E₁ ∧ j ∉ E₂) ∨ (j ∉ E₁ ∧ j ∈ E₂) := by
    by_contra hall
    push Not at hall
    apply hne
    ext j
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hj₁, hjI⟩; exact ⟨(hall j hjI).1 hj₁, hjI⟩
    · rintro ⟨hj₂, hjI⟩
      exact ⟨by_contra fun h1 ↦ (hall j hjI).2 h1 hj₂, hjI⟩
  obtain ⟨j, hjI, hdiff⟩ := hex
  rw [Finset.mem_Ico] at hjI
  have hy : a ^ j ∈ a ^ j • (diffSubgroup a b : Set G) :=
    Set.mem_smul_set.mpr ⟨1, (diffSubgroup a b).one_mem, mul_one _⟩
  have hc₁ := hExt₁.2.2.2 j hjI.1 hjI.2 (a ^ j) hy
  have hc₂ := hExt₂.2.2.2 j hjI.1 hjI.2 (a ^ j) hy
  rcases hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [h1, ↓reduceIte] at hc₁
    simp only [h2, ↓reduceIte] at hc₂
    exact not_both_mem_pathArcSet_cayley hab hExt₁.1.1.nodup (a ^ j) ⟨hc₂.1, hc₁.1⟩
  · simp only [h1, ↓reduceIte] at hc₁
    simp only [h2, ↓reduceIte] at hc₂
    exact not_both_mem_pathArcSet_cayley hab hExt₁.1.1.nodup (a ^ j) ⟨hc₁.1, hc₂.1⟩

end FixedReduction

/-! ### Section 2: Concrete Group Realizations -/

section ConcreteRealizations

/-- Explicit finite metacyclic extension `⟨a, b⟩` realizing arbitrary consistent parameters
`(q, g, r, t)` with `r ^ g = 1` and `(r - 1) * t = 0` modulo `q`. -/
@[ext]
structure CyclicExtension (q g : ℕ) [NeZero q] [NeZero g] (r t : ZMod q)
    (_hr : r ^ g = 1) (_hrt : (r - 1) * t = 0) where
  /-- Coordinate along the normal difference subgroup `⟨η⟩ ≃ ZMod q`. -/
  z : ZMod q
  /-- Coset coordinate along `G ⧸ ⟨η⟩ ≃ Fin g`. -/
  j : Fin g

namespace CyclicExtension

private lemma pow_mod_index {q g : ℕ} {r : ZMod q} (hr : r ^ g = 1) (k : ℕ) :
    r ^ (k % g) = r ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k g, pow_add, pow_mul, hr, one_pow, one_mul]

private lemma pow_mul_t {q : ℕ} {r t : ZMod q} (hrt : (r - 1) * t = 0) (k : ℕ) :
    r ^ k * t = t := by
  have h1 : r * t = t := by linear_combination hrt
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih, h1]

/-- Canonical generator `a` in `CyclicExtension q g r t`. -/
def genA (q g : ℕ) [NeZero q] [NeZero g] (r t : ZMod q)
    (hr : r ^ g = 1) (hrt : (r - 1) * t = 0) : CyclicExtension q g r t hr hrt :=
  ⟨if g = 1 then t else 0, ⟨1 % g, Nat.mod_lt 1 (NeZero.pos g)⟩⟩

/-- Canonical generator `b = η * a` in `CyclicExtension q g r t`. -/
def genB (q g : ℕ) [NeZero q] [NeZero g] (r t : ZMod q)
    (hr : r ^ g = 1) (hrt : (r - 1) * t = 0) : CyclicExtension q g r t hr hrt :=
  ⟨1 + if g = 1 then t else 0, ⟨1 % g, Nat.mod_lt 1 (NeZero.pos g)⟩⟩

/-- Canonical generator `η = b * a⁻¹` of the normal difference subgroup. -/
def eta (q g : ℕ) [NeZero q] [NeZero g] (r t : ZMod q)
    (hr : r ^ g = 1) (hrt : (r - 1) * t = 0) : CyclicExtension q g r t hr hrt :=
  ⟨1, ⟨0, NeZero.pos g⟩⟩

variable {q g : ℕ} [NeZero q] [NeZero g] {r t : ZMod q}
  {hr : r ^ g = 1} {hrt : (r - 1) * t = 0}

/-- Decidable equality on `CyclicExtension q g r t hr hrt`. -/
instance instDecidableEq : DecidableEq (CyclicExtension q g r t hr hrt) := fun x y ↦
  decidable_of_iff (x.z = y.z ∧ x.j = y.j)
    ⟨fun ⟨hz, hj⟩ ↦ CyclicExtension.ext hz hj, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- Finite enumeration of `CyclicExtension q g r t hr hrt` via `ZMod q × Fin g`. -/
instance instFintype : Fintype (CyclicExtension q g r t hr hrt) :=
  Fintype.ofEquiv (ZMod q × Fin g)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun x ↦ (x.z, x.j), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Cardinality of `CyclicExtension q g r t` equals `q * g`. -/
theorem card_eq : Fintype.card (CyclicExtension q g r t hr hrt) = q * g := by
  rw [Fintype.card_congr ⟨fun x ↦ (x.z, x.j), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Fintype.card_prod, ZMod.card, Fintype.card_fin]

/-- Identity element in `CyclicExtension`. -/
def oneAux : CyclicExtension q g r t hr hrt := ⟨0, ⟨0, NeZero.pos g⟩⟩

/-- Multiplication operation in `CyclicExtension`. -/
def mulAux (x y : CyclicExtension q g r t hr hrt) : CyclicExtension q g r t hr hrt :=
  ⟨x.z + r ^ x.j.val * y.z + (((x.j.val + y.j.val) / g : ℕ) : ZMod q) * t,
    ⟨(x.j.val + y.j.val) % g, Nat.mod_lt _ (NeZero.pos g)⟩⟩

/-- Inversion operation in `CyclicExtension`. -/
def invAux (x : CyclicExtension q g r t hr hrt) : CyclicExtension q g r t hr hrt :=
  if h0 : x.j.val = 0 then ⟨-x.z, ⟨0, NeZero.pos g⟩⟩
  else ⟨-r ^ (g - x.j.val) * x.z - t, ⟨g - x.j.val, by
    have hgpos : 0 < g := NeZero.pos g
    have hxj : x.j.val < g := x.j.isLt
    have hpos : 0 < x.j.val := Nat.pos_of_ne_zero h0
    omega⟩⟩

/-- Group structure on `CyclicExtension q g r t hr hrt`. -/
instance instGroup : Group (CyclicExtension q g r t hr hrt) where
  mul := mulAux
  one := oneAux
  inv := invAux
  mul_assoc x y z := by
    ext
    · change (mulAux (mulAux x y) z).z = (mulAux x (mulAux y z)).z
      dsimp only [mulAux]
      rw [pow_mod_index hr, mul_add, mul_add, ← mul_assoc, ← pow_add, pow_add r x.j.val y.j.val,
        ← mul_assoc (r ^ x.j.val) _ t, mul_assoc (r ^ x.j.val) _ t]
      have hrt' : r ^ x.j.val * ((((y.j.val + z.j.val) / g : ℕ) : ZMod q) * t) =
          (((y.j.val + z.j.val) / g : ℕ) : ZMod q) * t := by
        rw [mul_left_comm, pow_mul_t hrt]
      rw [hrt']
      have hdiv : (x.j.val + y.j.val) / g + ((x.j.val + y.j.val) % g + z.j.val) / g =
          (y.j.val + z.j.val) / g + (x.j.val + (y.j.val + z.j.val) % g) / g := by
        calc (x.j.val + y.j.val) / g + ((x.j.val + y.j.val) % g + z.j.val) / g
            = (g * ((x.j.val + y.j.val) / g) + ((x.j.val + y.j.val) % g + z.j.val)) / g := by
              rw [Nat.mul_add_div (NeZero.pos g)]
          _ = (x.j.val + y.j.val + z.j.val) / g := by
              rw [← add_assoc, Nat.div_add_mod]
          _ = (x.j.val + (y.j.val + z.j.val) % g + g * ((y.j.val + z.j.val) / g)) / g := by
              conv_rhs => rw [add_assoc, Nat.mod_add_div]
              rw [add_assoc]
          _ = (y.j.val + z.j.val) / g + (x.j.val + (y.j.val + z.j.val) % g) / g := by
              rw [Nat.add_mul_div_left _ _ (NeZero.pos g), add_comm]
      have hcast : (((x.j.val + y.j.val) / g + ((x.j.val + y.j.val) % g + z.j.val) / g : ℕ) :
          ZMod q) =
          (((y.j.val + z.j.val) / g + (x.j.val + (y.j.val + z.j.val) % g) / g : ℕ) : ZMod q) :=
        congrArg Nat.cast hdiv
      simp only [Nat.cast_add] at hcast
      linear_combination hcast * t
    · change (mulAux (mulAux x y) z).j.val = (mulAux x (mulAux y z)).j.val
      dsimp only [mulAux]
      simp [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]
  one_mul x := by
    ext
    · change (mulAux oneAux x).z = x.z
      simp [mulAux, oneAux, Nat.div_eq_of_lt x.j.isLt]
    · change (mulAux oneAux x).j.val = x.j.val
      simp [mulAux, oneAux, Nat.mod_eq_of_lt x.j.isLt]
  mul_one x := by
    ext
    · change (mulAux x oneAux).z = x.z
      simp [mulAux, oneAux, Nat.div_eq_of_lt x.j.isLt]
    · change (mulAux x oneAux).j.val = x.j.val
      simp [mulAux, oneAux, Nat.mod_eq_of_lt x.j.isLt]
  inv_mul_cancel x := by
    by_cases hx0 : x.j.val = 0
    · ext
      · change (mulAux (invAux x) x).z = oneAux.z
        simp [mulAux, oneAux, invAux, hx0, Nat.div_eq_of_lt (NeZero.pos g)]
      · change (mulAux (invAux x) x).j.val = oneAux.j.val
        simp [mulAux, oneAux, invAux, hx0]
    · have hadd : g - x.j.val + x.j.val = g := Nat.sub_add_cancel x.j.isLt.le
      ext
      · change (mulAux (invAux x) x).z = oneAux.z
        simp only [mulAux, oneAux, invAux, hx0, ↓reduceDIte, hadd,
          Nat.div_self (NeZero.pos g), Nat.cast_one, one_mul]
        ring
      · change (mulAux (invAux x) x).j.val = oneAux.j.val
        simp [mulAux, oneAux, invAux, hx0, hadd]

/-- First coordinate of `1` in `CyclicExtension`. -/
@[simp] theorem one_z : (1 : CyclicExtension q g r t hr hrt).z = 0 := rfl

/-- Second coordinate of `1` in `CyclicExtension`. -/
@[simp] theorem one_j : (1 : CyclicExtension q g r t hr hrt).j = ⟨0, NeZero.pos g⟩ := rfl

/-- First coordinate of multiplication in `CyclicExtension`. -/
@[simp] theorem mul_z (x y : CyclicExtension q g r t hr hrt) :
    (x * y).z = x.z + r ^ x.j.val * y.z + (((x.j.val + y.j.val) / g : ℕ) : ZMod q) * t := rfl

/-- Second coordinate of multiplication in `CyclicExtension`. -/
@[simp] theorem mul_j (x y : CyclicExtension q g r t hr hrt) :
    (x * y).j = ⟨(x.j.val + y.j.val) % g, Nat.mod_lt _ (NeZero.pos g)⟩ := rfl

/-- Natural-number coset coordinate of the inverse in `CyclicExtension`. -/
@[simp] theorem inv_j_val (x : CyclicExtension q g r t hr hrt) :
    (x⁻¹).j.val = if x.j.val = 0 then 0 else g - x.j.val := by
  change (invAux x).j.val = _
  dsimp only [invAux]; split_ifs <;> rfl

private lemma eta_pow (n : ℕ) :
    (eta q g r t hr hrt) ^ n = ⟨(n : ZMod q), ⟨0, NeZero.pos g⟩⟩ := by
  induction n with
  | zero => rw [pow_zero]; ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext
    · simp [eta, Nat.div_eq_of_lt (NeZero.pos g)]
    · simp [eta]

/-- Difference `genB * genA⁻¹` equals `eta`. -/
theorem genB_mul_genA_inv :
    genB q g r t hr hrt * (genA q g r t hr hrt)⁻¹ = eta q g r t hr hrt := by
  rw [mul_inv_eq_iff_eq_mul]
  ext
  · simp [genB, genA, eta]
  · simp [genB, genA, eta]

/-- Order of `genB * genA⁻¹` in `CyclicExtension q g r t` equals `q`. -/
theorem orderOf_diff_genA_genB :
    orderOf (genB q g r t hr hrt * (genA q g r t hr hrt)⁻¹) = q := by
  rw [genB_mul_genA_inv]
  refine orderOf_eq_of_pow_and_pow_div_prime ?_ ?_
  · ext
    · simp [eta_pow]
    · simp [eta_pow]
  · intro p hp hdiv hpow
    have hz : (((q / p : ℕ) : ZMod q)) = 0 := by
      have := congrArg z hpow
      simpa [eta_pow] using this
    have hqd : q ∣ q / p := (ZMod.natCast_eq_zero_iff (q / p) q).mp hz
    have hpos : 0 < q / p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hdiv) hp.pos
    have hle : q ≤ q / p := Nat.le_of_dvd hpos hqd
    have hlt : q / p < q := Nat.div_lt_self (NeZero.pos q) hp.one_lt
    omega

/-- Small powers `genA ^ k` (`k < g`) have first coordinate `0` and coset `k`. -/
theorem genA_pow_lt {k : ℕ} (hk : k < g) :
    (genA q g r t hr hrt) ^ k = ⟨0, ⟨k, hk⟩⟩ := by
  induction k with
  | zero => rw [pow_zero]; ext <;> simp
  | succ k ih =>
    have hg1 : g ≠ 1 := by omega
    have h1g : 1 % g = 1 := Nat.mod_eq_of_lt (by omega)
    rw [pow_succ, ih (by omega)]
    ext
    · simp [genA, hg1, h1g, Nat.div_eq_of_lt hk]
    · simp [genA, h1g, Nat.mod_eq_of_lt hk]

/-- Power identity `genA ^ g = eta ^ t.val` in `CyclicExtension`. -/
theorem genA_pow_index :
    (genA q g r t hr hrt) ^ g = (eta q g r t hr hrt) ^ t.val := by
  rw [eta_pow, ZMod.natCast_zmod_val]
  rcases eq_or_ne g 1 with hg1 | hgne
  · subst hg1; ext <;> simp [genA]
  · have hgp : 0 < g := NeZero.pos g
    have hgm1 : g - 1 < g := by omega
    have h1g : 1 % g = 1 := Nat.mod_eq_of_lt (by omega)
    have hpow : (genA q g r t hr hrt) ^ g =
        (genA q g r t hr hrt) ^ (g - 1) * genA q g r t hr hrt := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hpow, genA_pow_lt hgm1]
    ext
    · simp [genA, hgne, h1g, Nat.sub_add_cancel (by omega : 1 ≤ g), Nat.div_self hgp]
    · simp [genA, h1g, Nat.sub_add_cancel (by omega : 1 ≤ g)]

/-- `genA` and `genB` generate `CyclicExtension q g r t`. -/
theorem closure_genA_genB_eq_top :
    Subgroup.closure {genA q g r t hr hrt, genB q g r t hr hrt} = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro x
  have ha : genA q g r t hr hrt ∈ Subgroup.closure {genA q g r t hr hrt, genB q g r t hr hrt} :=
    Subgroup.subset_closure (by simp)
  have hb : genB q g r t hr hrt ∈ Subgroup.closure {genA q g r t hr hrt, genB q g r t hr hrt} :=
    Subgroup.subset_closure (by simp)
  have heta : eta q g r t hr hrt ∈
      Subgroup.closure {genA q g r t hr hrt, genB q g r t hr hrt} := by
    rw [← genB_mul_genA_inv]; exact Subgroup.mul_mem _ hb (Subgroup.inv_mem _ ha)
  have hx_eq : x = (eta q g r t hr hrt) ^ x.z.val * (genA q g r t hr hrt) ^ x.j.val := by
    rw [eta_pow, ZMod.natCast_zmod_val, genA_pow_lt x.j.isLt]
    ext
    · simp [Nat.div_eq_of_lt x.j.isLt]
    · simp [Nat.mod_eq_of_lt x.j.isLt]
  rw [hx_eq]
  exact Subgroup.mul_mem _ (Subgroup.pow_mem _ heta _) (Subgroup.pow_mem _ ha _)

/-- Membership in `diffSubgroup genA genB` characterizes the `j = 0` subgroup. -/
theorem diffSubgroup_genA_genB_mem_iff (x : CyclicExtension q g r t hr hrt) :
    x ∈ diffSubgroup (genA q g r t hr hrt) (genB q g r t hr hrt) ↔ x.j.val = 0 := by
  rw [mem_diffSubgroup_iff, genB_mul_genA_inv]
  constructor
  · intro hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have : ∃ m : ℕ, (eta q g r t hr hrt) ^ m = (eta q g r t hr hrt) ^ n := by
      let q' : ℤ := (orderOf (eta q g r t hr hrt) : ℤ)
      have hpos : 0 < q' := Int.natCast_pos.mpr (orderOf_pos _)
      refine ⟨(n % q').toNat, ?_⟩
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg n hpos.ne')]
      have hdiv : q' * (n / q') + n % q' = n := Int.mul_ediv_add_emod n q'
      calc (eta q g r t hr hrt) ^ (n % q')
          = ((eta q g r t hr hrt) ^ q') ^ (n / q') * (eta q g r t hr hrt) ^ (n % q') := by
            rw [zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
        _ = (eta q g r t hr hrt) ^ n := by rw [← zpow_mul, ← zpow_add, hdiv]
    obtain ⟨m, hm⟩ := this
    rw [← hm, eta_pow]
  · intro hx0
    have hx_eq : x = (eta q g r t hr hrt) ^ x.z.val := by
      rw [eta_pow, ZMod.natCast_zmod_val]
      ext
      · rfl
      · exact hx0
    rw [hx_eq]; exact Subgroup.npow_mem_zpowers _ _

/-- Normality of `diffSubgroup (genA ...) (genB ...)` in `CyclicExtension q g r t hr hrt`. -/
instance instNormalDiffSubgroupGenAGenB :
    (diffSubgroup (genA q g r t hr hrt) (genB q g r t hr hrt)).Normal := by
  refine ⟨fun n hn g' ↦ ?_⟩
  rw [diffSubgroup_genA_genB_mem_iff] at hn ⊢
  have hmul1 : (g' * n).j.val = g'.j.val := by
    rw [mul_j, Fin.val_mk, hn, add_zero, Nat.mod_eq_of_lt g'.j.isLt]
  rw [mul_j, Fin.val_mk, hmul1, inv_j_val]
  split_ifs with h0
  · simp [h0]
  · rw [Nat.add_sub_cancel' g'.j.isLt.le, Nat.mod_self]

/-- Index of `diffSubgroup genA genB` in `CyclicExtension q g r t` equals `g`. -/
theorem index_diffSubgroup_genA_genB :
    (diffSubgroup (genA q g r t hr hrt) (genB q g r t hr hrt)).index = g := by
  have hmul := orderOf_diff_mul_index (genA q g r t hr hrt) (genB q g r t hr hrt)
  rw [orderOf_diff_genA_genB, card_eq] at hmul
  exact mul_left_cancel₀ (NeZero.ne q) hmul

/-- Conjugation of `eta` by `genA` acts as raising to `r.val`. -/
theorem conj_eta_genA :
    genA q g r t hr hrt * eta q g r t hr hrt * (genA q g r t hr hrt)⁻¹ =
      (eta q g r t hr hrt) ^ r.val := by
  rw [mul_inv_eq_iff_eq_mul, eta_pow, ZMod.natCast_zmod_val]
  rcases eq_or_ne g 1 with hg1 | hgne
  · subst hg1
    have hr1 : r = 1 := by simpa using hr
    ext
    · simp [genA, eta, hr1]; ring
    · simp [genA, eta]
  · have hgp : 0 < g := NeZero.pos g
    have h1g : 1 % g = 1 := Nat.mod_eq_of_lt (by omega)
    ext
    · simp [genA, eta, hgne, h1g, Nat.div_eq_of_lt (by omega : 1 < g)]
    · simp [genA, eta, h1g]

/-- Natural-number residue of `coordR genA genB` equals `r.val`. -/
theorem coordR_val_genA_genB :
    (coordR (genA q g r t hr hrt) (genB q g r t hr hrt)).val = r.val := by
  have hpow := pow_coordR_eq_conj_diff (genA q g r t hr hrt) (genB q g r t hr hrt)
  have heta : genB q g r t hr hrt * (genA q g r t hr hrt)⁻¹ = eta q g r t hr hrt :=
    genB_mul_genA_inv
  conv_lhs at hpow => arg 1; rw [heta]
  conv_rhs at hpow => rw [heta, conj_eta_genA]
  rw [eta_pow, eta_pow] at hpow
  have hz := congrArg z hpow
  have hcast : ((r.val : ℕ) : ZMod q) = ((coordR (genA q g r t hr hrt)
      (genB q g r t hr hrt)).val : ZMod q) := by
    simpa [ZMod.natCast_zmod_val] using hz.symm
  have hlt1 : (coordR (genA q g r t hr hrt) (genB q g r t hr hrt)).val < q :=
    lt_of_lt_of_eq (ZMod.val_lt _) orderOf_diff_genA_genB
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (ZMod.val_lt r), ZMod.val_natCast_of_lt hlt1] at hval
  exact hval.symm

/-- Natural-number residue of `coordT genA genB` equals `t.val`. -/
theorem coordT_val_genA_genB :
    (coordT (genA q g r t hr hrt) (genB q g r t hr hrt)).val = t.val := by
  have hpow := pow_coordT_eq_pow_index (genA q g r t hr hrt) (genB q g r t hr hrt)
  have heta : genB q g r t hr hrt * (genA q g r t hr hrt)⁻¹ = eta q g r t hr hrt :=
    genB_mul_genA_inv
  conv_lhs at hpow => arg 1; rw [heta]
  rw [index_diffSubgroup_genA_genB, genA_pow_index, eta_pow, eta_pow] at hpow
  have hz := congrArg z hpow
  have hcast : ((t.val : ℕ) : ZMod q) = ((coordT (genA q g r t hr hrt)
      (genB q g r t hr hrt)).val : ZMod q) := by
    simpa [ZMod.natCast_zmod_val] using hz.symm
  have hlt1 : (coordT (genA q g r t hr hrt) (genB q g r t hr hrt)).val < q :=
    lt_of_lt_of_eq (ZMod.val_lt _) orderOf_diff_genA_genB
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (ZMod.val_lt t), ZMod.val_natCast_of_lt hlt1] at hval
  exact hval.symm

end CyclicExtension

private lemma cutSpectrum_congr {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hm : m₁ = m₂)
    {x : ZMod m₁} {y : ZMod m₂} (hxy : x.val = y.val) :
    cutSpectrum m₁ x = cutSpectrum m₂ y := by
  subst hm; rw [ZMod.val_injective m₁ hxy]

private lemma val_sub_congr {m₁ m₂ : ℕ} [NeZero m₂] (hm : m₁ = m₂)
    {x₁ y₁ : ZMod m₁} {x₂ y₂ : ZMod m₂} (hx : x₁.val = x₂.val) (hy : y₁.val = y₂.val) :
    (x₁ - y₁).val = (x₂ - y₂).val := by
  subst hm; rw [ZMod.val_injective m₁ hx, ZMod.val_injective m₁ hy]

/-- Realization of any parameter triple `(q, B, u)` with `2 ≤ q` on a finite abelian group:
taking `g = 2 * q + B.val` gives a commutative group `G` with generators `a, b` and subset
`E ⊆ Finset.Ico 1 g` whose parameters `(orderOf (b * a⁻¹), coordR a b, coordT a b, stateB,
returnResidue)` match `(q, 1, 0, B, u)` and whose prescribed-extension condition is equivalent to
`setDist (cutSpectrum q u) (cutSpectrum q (u - B)) ≤ 1`. -/
theorem exists_abelian_group_prescribed_realization (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (B u : ZMod q) :
    ∃ (G : Type) (_ : CommGroup G) (_ : Fintype G) (a b : G) (E : Finset ℕ),
      a ≠ b ∧ Subgroup.closure {a, b} = ⊤ ∧ 2 ≤ (diffSubgroup a b).index ∧
      E ⊆ Finset.Ico 1 (diffSubgroup a b).index ∧
      orderOf (b * a⁻¹) = q ∧
      coordR a b = 1 ∧ coordT a b = 0 ∧
      (stateB (orderOf (b * a⁻¹)) (diffSubgroup a b).index (coordR a b) (coordT a b)).val =
        B.val ∧
      (returnResidue (orderOf (b * a⁻¹)) (coordR a b) (coordT a b) E).val = u.val ∧
      (HasPrescribedExtension a b E ↔ setDist (cutSpectrum q u) (cutSpectrum q (u - B)) ≤ 1) := by
  have : Fact (1 < q) := ⟨hq⟩
  let g := 2 * q + B.val
  have hg2 : 2 ≤ g := by omega
  have : NeZero g := ⟨by omega⟩
  have hr : (1 : ZMod q) ^ g = 1 := one_pow g
  have hrt : ((1 : ZMod q) - 1) * (0 : ZMod q) = 0 := by ring
  let G := CyclicExtension q g 1 0 hr hrt
  let hcomm : CommGroup G :=
    { (inferInstance : Group G) with
      mul_comm := fun x y ↦ by
        dsimp only [G] at x y ⊢
        ext
        · change (x * y).z = (y * x).z; simp [CyclicExtension.mul_z, add_comm]
        · change (x * y).j.val = (y * x).j.val; simp [CyclicExtension.mul_j, add_comm] }
  let a := CyclicExtension.genA q g 1 0 hr hrt
  let b := CyclicExtension.genB q g 1 0 hr hrt
  let E := Finset.Ico 1 (1 + u.val)
  have hab : a ≠ b := by
    intro hEq
    have hz := congrArg CyclicExtension.z hEq
    simp only [a, b, CyclicExtension.genA, CyclicExtension.genB] at hz
    have h01 : (0 : ZMod q) = 1 := by linear_combination hz
    exact one_ne_zero h01.symm
  have hgen : Subgroup.closure {a, b} = ⊤ := CyclicExtension.closure_genA_genB_eq_top
  have hidx : (diffSubgroup a b).index = g := CyclicExtension.index_diffSubgroup_genA_genB
  have hord : orderOf (b * a⁻¹) = q := CyclicExtension.orderOf_diff_genA_genB
  have hfact_ord : Fact (1 < orderOf (b * a⁻¹)) := ⟨by rw [hord]; exact hq⟩
  have hE : E ⊆ Finset.Ico 1 (diffSubgroup a b).index := by
    rw [hidx]; intro k hk; simp only [E, Finset.mem_Ico] at hk ⊢
    have huq : u.val < q := ZMod.val_lt u
    omega
  have hr_eq : coordR a b = 1 := by
    apply ZMod.val_injective
    rw [CyclicExtension.coordR_val_genA_genB, ZMod.val_one, ZMod.val_one]
  have ht_eq : coordT a b = 0 := by
    apply ZMod.val_injective
    rw [CyclicExtension.coordT_val_genA_genB, ZMod.val_zero, ZMod.val_zero]
  have hBval : (stateB (orderOf (b * a⁻¹)) (diffSubgroup a b).index
      (coordR a b) (coordT a b)).val = B.val := by
    rw [stateB_def, hidx, hr_eq, ht_eq]
    simp only [mul_zero, one_pow, Finset.sum_const, Finset.card_range, zero_add]
    have hmod : g % q = B.val := by
      dsimp [g]
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (ZMod.val_lt B)]
    rw [nsmul_eq_mul, mul_one, ZMod.val_natCast, hord, hmod]
  have huval : (returnResidue (orderOf (b * a⁻¹)) (coordR a b) (coordT a b) E).val = u.val := by
    rw [returnResidue_def, hr_eq, ht_eq]
    simp only [one_pow, Finset.sum_const, zero_add]
    dsimp only [E]
    rw [Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.add_sub_cancel_left, ZMod.val_natCast, hord,
      Nat.mod_eq_of_lt (ZMod.val_lt u)]
  refine ⟨G, hcomm, inferInstance, a, b, E, hab, hgen, by omega, hE, hord, hr_eq,
    ht_eq, hBval, huval, ?_⟩
  rw [hasPrescribedExtension_iff_setDist_le_one hab hgen (by omega), Finset.inter_eq_left.mpr hE]
  rw [cutSpectrum_congr hord huval, cutSpectrum_congr hord (val_sub_congr hord huval hBval)]

end ConcreteRealizations

end Papers.arxiv_2610_03763
