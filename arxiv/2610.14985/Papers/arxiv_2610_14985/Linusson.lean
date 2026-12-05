module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Snellman, "Hilbert functions over the
   exterior algebra and f-vectors in higher rank II: Generalizing Linusson's count to sumsets of
   f-vectors", arXiv:2610.14985, https://arxiv.org/abs/2610.14985. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14985.Basic
public import Papers.arxiv_2610_14985.KruskalShadow
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs

import Papers.arxiv_2610_14985.DualityInverse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linusson's Recursion and Polynomiality in the Number of Vertices

This module proves Linusson's recursion for the $f$-vector counts $F^p(n)$ and $E^p(n, k)$
(Linusson 1999, Theorem 3.2; cited as `thm-linusson` in Jan Snellman's paper *"Hilbert functions
over the exterior algebra and $f$-vectors in higher rank II: Generalizing Linusson's count to
sumsets of $f$-vectors"*, `arXiv:2610.14985`) together with Linusson's polynomiality theorem
(Linusson 1999, Theorem 3.3 and Proposition 2.8, used in `thm-poly-p`, `thm-asymptotics-p`, and
`thm-asymptotics-p-proper`). All statements are proved unconditionally under standard Lean axioms.

## Main declarations

- Boundary values and $n = p$ identities: `linussonF_neg_one`, `linussonF_zero_right`,
  `linussonF_zero_left`, `linussonE_neg_one_right`, `linussonE_self`, `linussonE_eq_zero_of_gt`,
  `linussonF_eq_sum_linussonE`, `linussonF_self_eq_one_add`, `linussonE_self_of_lt`,
  `linussonE_self_self`.
- Main recursion for $1 \le n < p$ via last-vertex peeling on compressed order ideals:
  `linussonE_rec_lt`, `linussonF_rec_lt`, `linussonE_succ_eq_add_sum`.
- Discrete antidifferentiation on `Polynomial ℚ`: `exists_poly_antidiff`,
  `exists_poly_of_finite_diff`.
- Exact polynomiality in $p$, degrees, and positive leading coefficients:
  `linussonEPoly`, `linussonEPoly_eval`, `linussonEPoly_natDegree`,
  `linussonEPoly_leadingCoeff_pos`, `linussonEPoly_ne_zero`, `linussonEPoly_self`,
  `linussonEPoly_leadingCoeff_self`, `linussonEPoly_leadingCoeff_zero`,
  `linussonEPoly_leadingCoeff_succ`, `linussonFPoly`, `linussonFPoly_eval`,
  `linussonFPoly_natDegree`, `linussonFPoly_leadingCoeff`, `linussonFPoly_leadingCoeff_pos`,
  `properCardPoly`, `properCardPoly_eval`, `properCardPoly_natDegree`,
  `properCardPoly_leadingCoeff`, `properCardPoly_leadingCoeff_pos`.

## Source correspondence

- Compiled TeX: `exterior-convex_article2_arxiv.tex`
  (`arXiv:2610.14985`).
- Section 3: boundary values, `linussonF_self_eq_one_add`, `linussonE_self_of_lt`,
  `linussonE_self_self`, `linussonE_rec_lt`, `linussonF_rec_lt`.
- Section 9: Linusson's Theorem 3.3 & Proposition 2.8 proved as
  `linussonEPoly`, `linussonFPoly`, `properCardPoly` and their degree/leading-coefficient APIs.
-/

public section

namespace Papers.arxiv_2610_14985

/-! ### Boundary Values and the $n = p$ Case (`thm-linusson`) -/

/-- Boundary value $F^p(-1) = 1$ (`thm-linusson`). -/
@[simp]
theorem linussonF_neg_one (p : ℕ) : linussonF p (-1) = 1 := by
  rw [linussonF_of_ge_neg_one p le_rfl, FSetGenInt_neg_one, Finset.card_singleton]

/-- Boundary value $F^p(0) = 2$ (`thm-linusson`). -/
@[simp]
theorem linussonF_zero_right (p : ℕ) : linussonF p 0 = 2 := by
  rw [linussonF_of_ge_neg_one p (by omega)]
  let s₀ : ℤ →₀ ℤ := fVec (fullSkeleton p 0)
  have hs₀0 : s₀ 0 = 1 := by simpa [s₀] using fVec_fullSkeleton_apply_natCast p 0 0
  have hne : (0 : ℤ →₀ ℤ) ≠ s₀ := fun h ↦ by
    have := congrArg (fun s : ℤ →₀ ℤ ↦ s 0) h; simp [hs₀0] at this
  have heq : FSetGenInt 0 p = {0, s₀} := by
    ext s
    simp only [mem_FSetGenInt_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hs, hgt⟩
      obtain ⟨Δ, rfl⟩ := mem_FSet_iff.mp hs
      have h0nn : 0 ≤ fVec Δ 0 := fVec_nonneg Δ 0
      have h0le : fVec Δ 0 ≤ 1 := by simpa using fVec_le_choose Δ 0
      rcases (by omega : fVec Δ 0 = 0 ∨ fVec Δ 0 = 1) with h0 | h1
      · left; ext j
        rcases lt_trichotomy j 0 with hneg | rfl | hpos
        · exact fVec_apply_of_neg Δ hneg
        · exact h0
        · exact hgt j hpos
      · right; ext j
        rcases lt_trichotomy j 0 with hneg | rfl | hpos
        · rw [fVec_apply_of_neg Δ hneg, fVec_apply_of_neg _ hneg]
        · omega
        · rw [hgt j hpos, ← Int.toNat_of_nonneg (by omega : 0 ≤ j),
            fVec_fullSkeleton_apply_natCast]
          simp [show ¬(j.toNat ≤ 0) by omega]
    · rintro (rfl | rfl)
      · exact ⟨mem_FSet_iff.mpr ⟨⊥, fVec_bot p⟩, fun _ _ ↦ rfl⟩
      · refine ⟨mem_FSet_iff.mpr ⟨fullSkeleton p 0, rfl⟩, fun j hj ↦ ?_⟩
        rw [← Int.toNat_of_nonneg (by omega : 0 ≤ j), fVec_fullSkeleton_apply_natCast]
        simp [show ¬(j.toNat ≤ 0) by omega]
  rw [heq, Finset.card_pair hne]

/-- Boundary value $F^0(n) = 2$ for every $n \in \mathbb{N}$ (`thm-linusson`). -/
theorem linussonF_zero_left {n : ℕ} : linussonF 0 (n : ℤ) = 2 := by
  rw [linussonF_natCast, FSetGen_eq_FSet_of_le (Nat.zero_le n), ← FSetGen_self 0,
    ← linussonF_natCast 0 0, Nat.cast_zero, linussonF_zero_right]

/-- Boundary value $E^p(m, -1) = 1$ for $m \ge -1$ (`thm-linusson`). -/
@[simp]
theorem linussonE_neg_one_right {p : ℕ} {m : ℤ} (hm : -1 ≤ m) :
    linussonE p m (-1) = 1 := by
  rw [linussonE_of_ge p hm le_rfl]
  have heq : (FSetGenInt m p).filter (fun s ↦ (indegStat p s : ℤ) = -1 + 1) = {0} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_singleton, mem_FSetGenInt_iff]
    exact ⟨fun ⟨⟨hs, _⟩, hind⟩ ↦ (indegStat_eq_zero_iff_eq_zero hs).mp (by omega),
      fun h ↦ h ▸ ⟨⟨mem_FSet_iff.mpr ⟨⊥, fVec_bot p⟩, fun _ _ ↦ rfl⟩, by simp⟩⟩
  rw [heq, Finset.card_singleton]

/-- Diagonal boundary value $E^p(m, m) = 1$ for $-1 \le m \le p$ (`thm-linusson`). -/
theorem linussonE_self {p : ℕ} {m : ℤ} (hm1 : -1 ≤ m) (hm2 : m ≤ (p : ℤ)) :
    linussonE p m m = 1 := by
  by_cases hmneg : m = -1
  · subst hmneg; exact linussonE_neg_one_right le_rfl
  · set k : ℕ := m.toNat
    have hk_eq : (k : ℤ) = m := Int.toNat_of_nonneg (by omega)
    have hkp : k ≤ p := by omega
    rw [linussonE_of_ge p hm1 hm1]
    let s₀ : ℤ →₀ ℤ := fVec (fullSkeleton p k)
    have heq : (FSetGenInt m p).filter (fun s ↦ (indegStat p s : ℤ) = m + 1) = {s₀} := by
      ext s; simp only [Finset.mem_filter, Finset.mem_singleton, mem_FSetGenInt_iff]
      constructor
      · rintro ⟨⟨hs, hgt⟩, hind⟩
        obtain ⟨Δ, rfl⟩ := mem_FSet_iff.mp hs
        have hle_ind : k + 1 ≤ indegStat p (fVec Δ) := by omega
        ext j
        by_cases hj0 : j < 0
        · rw [fVec_apply_of_neg Δ hj0, fVec_apply_of_neg _ hj0]
        · by_cases hjm : j ≤ m
          · set r : ℕ := j.toNat
            have hr_eq : (r : ℤ) = j := Int.toNat_of_nonneg (by omega)
            have hrk : r ≤ k := by omega
            have hge := (le_indegStat_iff (by omega : k + 1 ≤ p + 1)).mp hle_ind r (by omega)
            rw [← hr_eq, fVec_fullSkeleton_apply_natCast]; simp only [hrk, ↓reduceIte]
            exact le_antisymm (fVec_le_choose Δ r) hge
          · rw [hgt j (by omega), ← Int.toNat_of_nonneg (by omega : 0 ≤ j),
              fVec_fullSkeleton_apply_natCast]
            simp [show ¬(j.toNat ≤ k) by omega]
      · rintro rfl
        refine ⟨⟨mem_FSet_iff.mpr ⟨fullSkeleton p k, rfl⟩, fun j hj ↦ ?_⟩, ?_⟩
        · rw [← Int.toNat_of_nonneg (by omega : 0 ≤ j), fVec_fullSkeleton_apply_natCast]
          simp [show ¬(j.toNat ≤ k) by omega]
        · rw [indegStat_fVec_fullSkeleton hkp]; omega
    rw [heq, Finset.card_singleton]

/-- Vanishing above the diagonal: $E^p(m, k) = 0$ for $k > m$ (`thm-linusson`). -/
theorem linussonE_eq_zero_of_gt {p : ℕ} {m k : ℤ} (hk : m < k) : linussonE p m k = 0 := by
  rw [linussonE_def]
  split_ifs with h
  · rw [Finset.card_eq_zero]; ext s
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, mem_FSetGenInt_iff]
    rintro ⟨hs, hgt⟩ hind
    have htop := (topStat_le_iff_of_mem_FSet hs h.1).mpr hgt
    have hind_le := indegStat_le_topStat_add_one hs
    omega
  · rfl

/-- Decomposition $F^p(m) = \sum_{k=-1}^{m} E^p(m, k)$ for $m \ge -1$ (`thm-linusson`). -/
theorem linussonF_eq_sum_linussonE {p : ℕ} {m : ℤ} (hm1 : -1 ≤ m) :
    linussonF p m = ∑ k ∈ Finset.Icc (-1 : ℤ) m, linussonE p m k := by
  rw [linussonF_of_ge_neg_one p hm1]
  have hmaps : ∀ s ∈ FSetGenInt m p, (indegStat p s : ℤ) - 1 ∈ Finset.Icc (-1 : ℤ) m := by
    intro s hs
    have hs' := mem_FSetGenInt_iff.mp hs
    have htop := (topStat_le_iff_of_mem_FSet hs'.1 hm1).mpr hs'.2
    have hind := indegStat_le_topStat_add_one hs'.1
    rw [Finset.mem_Icc]; omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk; rw [linussonE_of_ge p hm1 hk.1]
  congr 1; ext s; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hs, h⟩ ↦ ⟨hs, by omega⟩, fun ⟨hs, h⟩ ↦ ⟨hs, by omega⟩⟩

private lemma FSetGenInt_self_eq_insert {p : ℕ} (hp : 1 ≤ p) :
    FSetGenInt (p : ℤ) p =
      insert (fVec (⊤ : LowerSet (Finset (Fin p)))) (FSetGenInt ((p - 1 : ℕ) : ℤ) p) ∧
    fVec (⊤ : LowerSet (Finset (Fin p))) ∉ FSetGenInt ((p - 1 : ℕ) : ℤ) p := by
  have hnotmem : fVec (⊤ : LowerSet (Finset (Fin p))) ∉ FSetGenInt ((p - 1 : ℕ) : ℤ) p := by
    intro hmem
    have hzero := (mem_FSetGenInt_iff.mp hmem).2 (p : ℤ) (by omega)
    rw [fVec_top_apply_natCast, Nat.choose_self] at hzero; omega
  refine ⟨?_, hnotmem⟩
  ext s; simp only [Finset.mem_insert, mem_FSetGenInt_iff]
  constructor
  · rintro ⟨hs, hgt⟩
    by_cases hsp : s (p : ℤ) = 0
    · right
      refine ⟨hs, fun j hj ↦ ?_⟩
      rcases (by omega : j = (p : ℤ) ∨ (p : ℤ) < j) with rfl | hlt
      · exact hsp
      · exact hgt j hlt
    · left
      obtain ⟨Δ, rfl⟩ := mem_FSet_iff.mp hs
      have hpos : 0 < (Δ.facesOfCard p).card := by
        rw [← LowerSet.faceCount_def]; rw [fVec_apply_natCast] at hsp; omega
      obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hpos
      rw [LowerSet.mem_facesOfCard] at hσ
      have huniv : σ = Finset.univ := Finset.eq_univ_of_card σ (by simpa using hσ.2)
      have htop : Δ = ⊤ :=
        SetLike.ext fun τ ↦ ⟨fun _ ↦ trivial, fun _ ↦ Δ.lower (Finset.subset_univ τ) (huniv ▸ hσ.1)⟩
      rw [htop]
  · rintro (rfl | ⟨hs, hgt⟩)
    · exact ⟨mem_FSet_iff.mpr ⟨⊤, rfl⟩, fun j hj ↦ fVec_apply_of_gt _ hj⟩
    · exact ⟨hs, fun j hj ↦ hgt j (by omega)⟩

/-- Case $n = p$: $F^p(p) = 1 + F^p(p - 1)$ for $p \ge 1$ (`thm-linusson`, `eq:auto-8`). -/
theorem linussonF_self_eq_one_add {p : ℕ} (hp : 1 ≤ p) :
    linussonF p (p : ℤ) = 1 + linussonF p ((p - 1 : ℕ) : ℤ) := by
  rw [linussonF_of_ge_neg_one p (by omega), linussonF_of_ge_neg_one p (by omega)]
  obtain ⟨heq, hnot⟩ := FSetGenInt_self_eq_insert hp
  rw [heq, Finset.card_insert_of_notMem hnot, add_comm]

/-- Case $k < n = p$: $E^p(p, k) = E^p(p - 1, k)$ (`thm-linusson`, `eq:auto-9`). -/
theorem linussonE_self_of_lt {p k : ℕ} (hk : k < p) :
    linussonE p (p : ℤ) (k : ℤ) = linussonE p ((p - 1 : ℕ) : ℤ) (k : ℤ) := by
  rw [linussonE_of_ge p (by omega) (by omega), linussonE_of_ge p (by omega) (by omega)]
  obtain ⟨heq, _⟩ := FSetGenInt_self_eq_insert (by omega : 1 ≤ p)
  rw [heq, Finset.filter_insert]
  have hne : p ≠ k := by omega
  simp [hne]

/-- Case $k = n = p$: $E^p(p, p) = 1$ (`thm-linusson`, `eq:auto-9`). -/
@[simp]
theorem linussonE_self_self (p : ℕ) : linussonE p (p : ℤ) (p : ℤ) = 1 :=
  linussonE_self (by omega) le_rfl

/-! ### Last-Vertex Peeling Bijection on Compressed Complexes (`thm-linusson`) -/

private def projLast {q : ℕ} (τ : Finset (Fin (q + 1))) : Finset (Fin q) :=
  Finset.univ.filter (fun x : Fin q ↦ Fin.castSuccEmb x ∈ τ)

private lemma mem_projLast_iff {q : ℕ} {τ : Finset (Fin (q + 1))} {x : Fin q} :
    x ∈ projLast τ ↔ Fin.castSuccEmb x ∈ τ := by
  rw [projLast, Finset.mem_filter]; simp

private lemma projLast_mono {q : ℕ} {τ₁ τ₂ : Finset (Fin (q + 1))} (h : τ₁ ⊆ τ₂) :
    projLast τ₁ ⊆ projLast τ₂ := fun _ hx ↦ mem_projLast_iff.mpr (h (mem_projLast_iff.mp hx))

private lemma map_castSucc_projLast {q : ℕ} (τ : Finset (Fin (q + 1))) :
    (projLast τ).map Fin.castSuccEmb = τ.erase (Fin.last q) := by
  ext y
  refine Fin.lastCases (by simp [Fin.castSucc_ne_last]) (fun x ↦ ?_) y
  simp [mem_projLast_iff, Fin.castSucc_ne_last]

private lemma map_castSucc_projLast_of_notMem {q : ℕ} {τ : Finset (Fin (q + 1))}
    (h : Fin.last q ∉ τ) : (projLast τ).map Fin.castSuccEmb = τ := by
  rw [map_castSucc_projLast, Finset.erase_eq_of_notMem h]

private lemma insert_last_map_projLast_of_mem {q : ℕ} {τ : Finset (Fin (q + 1))}
    (h : Fin.last q ∈ τ) : insert (Fin.last q) ((projLast τ).map Fin.castSuccEmb) = τ := by
  rw [map_castSucc_projLast, Finset.insert_erase h]

private lemma projLast_map_castSucc {q : ℕ} (σ : Finset (Fin q)) :
    projLast (σ.map Fin.castSuccEmb) = σ := by
  ext x; simp [mem_projLast_iff]

private lemma projLast_insert_last_map_castSucc {q : ℕ} (σ : Finset (Fin q)) :
    projLast (insert (Fin.last q) (σ.map Fin.castSuccEmb)) = σ := by
  ext x; simp [mem_projLast_iff, Fin.castSucc_ne_last]

private lemma last_notMem_map_castSucc {q : ℕ} (σ : Finset (Fin q)) :
    Fin.last q ∉ σ.map Fin.castSuccEmb := by
  simp [Fin.castSucc_ne_last]

private lemma insert_last_map_castSucc_inj (q : ℕ) :
    Function.Injective
      (fun σ : Finset (Fin q) ↦ insert (Fin.last q) (σ.map Fin.castSuccEmb)) := fun _ _ h ↦ by
  have h' := congrArg projLast h
  rwa [projLast_insert_last_map_castSucc, projLast_insert_last_map_castSucc] at h'

private def delLast {q : ℕ} (Δ : LowerSet (Finset (Fin (q + 1)))) :
    LowerSet (Finset (Fin q)) :=
  ⟨{σ | σ.map Fin.castSuccEmb ∈ Δ},
    fun _ _ hle hσ ↦ Δ.lower (Finset.map_subset_map.mpr hle) hσ⟩

private def linkLast {q : ℕ} (Δ : LowerSet (Finset (Fin (q + 1)))) :
    LowerSet (Finset (Fin q)) :=
  ⟨{σ | insert (Fin.last q) (σ.map Fin.castSuccEmb) ∈ Δ},
    fun _ _ hle hσ ↦
      Δ.lower (Finset.insert_subset_insert _ (Finset.map_subset_map.mpr hle)) hσ⟩

private lemma mem_delLast_iff {q : ℕ} {Δ : LowerSet (Finset (Fin (q + 1)))} {σ : Finset (Fin q)} :
    σ ∈ delLast Δ ↔ σ.map Fin.castSuccEmb ∈ Δ := by rfl

private lemma mem_linkLast_iff {q : ℕ} {Δ : LowerSet (Finset (Fin (q + 1)))}
    {σ : Finset (Fin q)} :
    σ ∈ linkLast Δ ↔ insert (Fin.last q) (σ.map Fin.castSuccEmb) ∈ Δ := by rfl

private def glueLast {q : ℕ} (Δ₀ Δ₁ : LowerSet (Finset (Fin q))) (hsub : Δ₁ ≤ Δ₀) :
    LowerSet (Finset (Fin (q + 1))) :=
  ⟨{τ | if Fin.last q ∈ τ then projLast τ ∈ Δ₁ else projLast τ ∈ Δ₀}, by
    intro τ₂ τ₁ hle hτ₂
    change (if Fin.last q ∈ τ₂ then projLast τ₂ ∈ Δ₁ else projLast τ₂ ∈ Δ₀) at hτ₂
    change (if Fin.last q ∈ τ₁ then projLast τ₁ ∈ Δ₁ else projLast τ₁ ∈ Δ₀)
    have hpm := projLast_mono hle
    by_cases h1 : Fin.last q ∈ τ₁
    · have h2 : Fin.last q ∈ τ₂ := hle h1
      simp only [h1, h2, ↓reduceIte] at hτ₂ ⊢; exact Δ₁.lower hpm hτ₂
    · simp only [h1, ↓reduceIte]
      by_cases h2 : Fin.last q ∈ τ₂
      · simp only [h2, ↓reduceIte] at hτ₂; exact Δ₀.lower hpm (hsub hτ₂)
      · simp only [h2, ↓reduceIte] at hτ₂; exact Δ₀.lower hpm hτ₂⟩

private lemma mem_glueLast_iff {q : ℕ} {Δ₀ Δ₁ : LowerSet (Finset (Fin q))} (hsub : Δ₁ ≤ Δ₀)
    {τ : Finset (Fin (q + 1))} :
    τ ∈ glueLast Δ₀ Δ₁ hsub ↔
      if Fin.last q ∈ τ then projLast τ ∈ Δ₁ else projLast τ ∈ Δ₀ := by rfl

private lemma delLast_glueLast {q : ℕ} {Δ₀ Δ₁ : LowerSet (Finset (Fin q))} (hsub : Δ₁ ≤ Δ₀) :
    delLast (glueLast Δ₀ Δ₁ hsub) = Δ₀ :=
  SetLike.ext fun σ ↦ by simp [mem_delLast_iff, mem_glueLast_iff, projLast_map_castSucc]

private lemma linkLast_glueLast {q : ℕ} {Δ₀ Δ₁ : LowerSet (Finset (Fin q))} (hsub : Δ₁ ≤ Δ₀) :
    linkLast (glueLast Δ₀ Δ₁ hsub) = Δ₁ :=
  SetLike.ext fun σ ↦ by
    simp [mem_linkLast_iff, mem_glueLast_iff, projLast_insert_last_map_castSucc]

private lemma ext_delLast_linkLast {q : ℕ} {Δ Δ' : LowerSet (Finset (Fin (q + 1)))}
    (h0 : delLast Δ = delLast Δ') (h1 : linkLast Δ = linkLast Δ') : Δ = Δ' :=
  SetLike.ext fun τ ↦ by
    by_cases hlast : Fin.last q ∈ τ
    · have hmem : ∀ Γ : LowerSet (Finset (Fin (q + 1))), τ ∈ Γ ↔ projLast τ ∈ linkLast Γ :=
        fun Γ ↦ by rw [mem_linkLast_iff, insert_last_map_projLast_of_mem hlast]
      rw [hmem Δ, hmem Δ', h1]
    · have hmem : ∀ Γ : LowerSet (Finset (Fin (q + 1))), τ ∈ Γ ↔ projLast τ ∈ delLast Γ :=
        fun Γ ↦ by rw [mem_delLast_iff, map_castSucc_projLast_of_notMem hlast]
      rw [hmem Δ, hmem Δ', h0]

private lemma facesOfCard_eq_delLast_union_linkLast {q l : ℕ} (hl : 1 ≤ l)
    (Δ : LowerSet (Finset (Fin (q + 1)))) :
    Δ.facesOfCard l =
      ((delLast Δ).facesOfCard l).map (Finset.mapEmbedding Fin.castSuccEmb).toEmbedding ∪
        ((linkLast Δ).facesOfCard (l - 1)).image
          (fun σ ↦ insert (Fin.last q) (σ.map Fin.castSuccEmb)) := by
  ext τ
  simp only [LowerSet.mem_facesOfCard, Finset.mem_union, Finset.mem_map, Finset.mem_image,
    mem_delLast_iff, mem_linkLast_iff]
  by_cases hlast : Fin.last q ∈ τ
  · constructor
    · rintro ⟨hτ, hcard⟩; right
      refine ⟨projLast τ, ⟨?_, ?_⟩, insert_last_map_projLast_of_mem hlast⟩
      · rwa [insert_last_map_projLast_of_mem hlast]
      · have hc := congrArg Finset.card (insert_last_map_projLast_of_mem hlast)
        rw [Finset.card_insert_of_notMem (last_notMem_map_castSucc _), Finset.card_map] at hc
        omega
    · rintro (⟨σ, _, hmap⟩ | ⟨σ, ⟨hσ, hc⟩, rfl⟩)
      · change σ.map Fin.castSuccEmb = τ at hmap
        exact absurd (hmap ▸ hlast) (last_notMem_map_castSucc σ)
      · refine ⟨hσ, ?_⟩
        rw [Finset.card_insert_of_notMem (last_notMem_map_castSucc σ), Finset.card_map, hc]; omega
  · constructor
    · rintro ⟨hτ, hcard⟩; left
      refine ⟨projLast τ, ⟨?_, ?_⟩, map_castSucc_projLast_of_notMem hlast⟩
      · rwa [map_castSucc_projLast_of_notMem hlast]
      · have hc := congrArg Finset.card (map_castSucc_projLast_of_notMem hlast)
        rw [Finset.card_map] at hc; omega
    · rintro (⟨σ, ⟨hσ, hc⟩, hmap⟩ | ⟨σ, _, hins⟩)
      · change σ.map Fin.castSuccEmb = τ at hmap
        rw [← hmap]; exact ⟨hσ, by rw [Finset.card_map, hc]⟩
      · exact absurd (hins ▸ Finset.mem_insert_self _ _) hlast

private lemma faceCount_zero_delLast {q : ℕ} (Δ : LowerSet (Finset (Fin (q + 1)))) :
    (delLast Δ).faceCount 0 = Δ.faceCount 0 := by
  rw [LowerSet.faceCount_def, LowerSet.faceCount_def]
  refine Finset.card_bij (fun σ _ ↦ σ.map Fin.castSuccEmb)
    (fun σ hσ ↦ by
      rw [LowerSet.mem_facesOfCard] at hσ ⊢; exact ⟨hσ.1, by rw [Finset.card_map, hσ.2]⟩)
    (fun _ _ _ _ h ↦ Finset.map_injective Fin.castSuccEmb h) (fun τ hτ ↦ ?_)
  rw [LowerSet.mem_facesOfCard] at hτ
  have hτ0 : τ = ∅ := Finset.card_eq_zero.mp hτ.2
  exact ⟨∅, LowerSet.mem_facesOfCard.mpr
    ⟨mem_delLast_iff.mpr (by simpa [hτ0] using hτ.1), rfl⟩, by simp [hτ0]⟩

private lemma faceCount_eq_delLast_add_linkLast {q l : ℕ} (hl : 1 ≤ l)
    (Δ : LowerSet (Finset (Fin (q + 1)))) :
    Δ.faceCount l = (delLast Δ).faceCount l + (linkLast Δ).faceCount (l - 1) := by
  rw [LowerSet.faceCount_def, LowerSet.faceCount_def, LowerSet.faceCount_def,
    facesOfCard_eq_delLast_union_linkLast hl Δ]
  have hdisj : Disjoint
      (((delLast Δ).facesOfCard l).map (Finset.mapEmbedding Fin.castSuccEmb).toEmbedding)
      (((linkLast Δ).facesOfCard (l - 1)).image
        (fun σ ↦ insert (Fin.last q) (σ.map Fin.castSuccEmb))) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨σ₁, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨σ₂, _, hσ₂⟩ := Finset.mem_image.mp h2
      change insert (Fin.last q) (σ₂.map Fin.castSuccEmb) = σ₁.map Fin.castSuccEmb at hσ₂
      exact last_notMem_map_castSucc σ₁ (hσ₂ ▸ Finset.mem_insert_self _ _)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map,
    Finset.card_image_of_injective _ (insert_last_map_castSucc_inj q)]

private lemma isInitSeg_zero {p : ℕ} (Δ : LowerSet (Finset (Fin p))) :
    Finset.Colex.IsInitSeg (Δ.facesOfCard 0) 0 :=
  ⟨fun _ hσ ↦ (LowerSet.mem_facesOfCard.mp hσ).2, fun _ _ hσ ⟨hlt, ht⟩ ↦ by
    rw [Finset.card_eq_zero.mp (LowerSet.mem_facesOfCard.mp hσ).2, Finset.card_eq_zero.mp ht] at hlt
    exact absurd hlt (lt_irrefl _)⟩

private lemma union_castSucc_insertLast_inj {q : ℕ} {A₁ A₂ B₁ B₂ : Finset (Finset (Fin q))}
    (h : A₁.map (Finset.mapEmbedding Fin.castSuccEmb).toEmbedding ∪
          B₁.image (fun σ ↦ insert (Fin.last q) (σ.map Fin.castSuccEmb)) =
        A₂.map (Finset.mapEmbedding Fin.castSuccEmb).toEmbedding ∪
          B₂.image (fun σ ↦ insert (Fin.last q) (σ.map Fin.castSuccEmb))) :
    A₁ = A₂ ∧ B₁ = B₂ := by
  have hmemA : ∀ (A B : Finset (Finset (Fin q))) (σ : Finset (Fin q)),
      σ.map Fin.castSuccEmb ∈ A.map (Finset.mapEmbedding Fin.castSuccEmb).toEmbedding ∪
        B.image (fun s ↦ insert (Fin.last q) (s.map Fin.castSuccEmb)) ↔ σ ∈ A := fun A B σ ↦ by
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_image]
    refine ⟨fun hx ↦ hx.elim (fun ⟨u, hu, heq⟩ ↦ ?_) (fun ⟨u, _, heq⟩ ↦ ?_),
      fun hσ ↦ Or.inl ⟨σ, hσ, rfl⟩⟩
    · change u.map Fin.castSuccEmb = σ.map Fin.castSuccEmb at heq
      exact (Finset.map_injective Fin.castSuccEmb heq) ▸ hu
    · exact absurd (heq ▸ Finset.mem_insert_self _ _) (last_notMem_map_castSucc σ)
  have hmemB : ∀ (A B : Finset (Finset (Fin q))) (σ : Finset (Fin q)),
      insert (Fin.last q) (σ.map Fin.castSuccEmb) ∈
        A.map (Finset.mapEmbedding Fin.castSuccEmb).toEmbedding ∪
        B.image (fun s ↦ insert (Fin.last q) (s.map Fin.castSuccEmb)) ↔ σ ∈ B := fun A B σ ↦ by
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_image]
    refine ⟨fun hx ↦ hx.elim (fun ⟨u, _, heq⟩ ↦ ?_) (fun ⟨u, hu, heq⟩ ↦ ?_),
      fun hσ ↦ Or.inr ⟨σ, hσ, rfl⟩⟩
    · change u.map Fin.castSuccEmb = insert (Fin.last q) (σ.map Fin.castSuccEmb) at heq
      exact absurd (heq ▸ Finset.mem_insert_self _ _) (last_notMem_map_castSucc u)
    · exact (insert_last_map_castSucc_inj q heq) ▸ hu
  exact ⟨Finset.ext fun σ ↦ by rw [← hmemA A₁ B₁, ← hmemA A₂ B₂, h],
    Finset.ext fun σ ↦ by rw [← hmemB A₁ B₁, ← hmemB A₂ B₂, h]⟩

private lemma facesOfCard_delLast_linkLast_of_isCompressed {q l : ℕ} (hl : 1 ≤ l)
    {Δ : LowerSet (Finset (Fin (q + 1)))} (hΔ : IsCompressed Δ) :
    ((Δ.faceCount l ≤ q.choose l) →
      (delLast Δ).facesOfCard l = colexInitSeg q l (Δ.faceCount l) ∧
      (linkLast Δ).facesOfCard (l - 1) = ∅) ∧
    ((q.choose l ≤ Δ.faceCount l) →
      (delLast Δ).facesOfCard l = (Finset.univ : Finset (Fin q)).powersetCard l ∧
      (linkLast Δ).facesOfCard (l - 1) = colexInitSeg q (l - 1) (Δ.faceCount l - q.choose l)) := by
  have hstrat := facesOfCard_eq_colexInitSeg_of_isCompressed hΔ l
  have hpart := facesOfCard_eq_delLast_union_linkLast hl Δ
  have hhi : Δ.faceCount l ≤ (q + 1).choose l := by
    have := fVec_le_choose Δ l; rw [fVec_apply_natCast] at this; exact_mod_cast this
  refine ⟨fun hle ↦ union_castSucc_insertLast_inj ?_, fun hlo ↦ union_castSucc_insertLast_inj ?_⟩
  · rw [Finset.image_empty, Finset.union_empty, ← colexInitSeg_succ_of_le hle, ← hstrat, hpart]
  · rw [← colexInitSeg_succ_of_ge hl hlo hhi, ← hstrat, hpart]

private lemma isCompressed_delLast {q : ℕ} {Δ : LowerSet (Finset (Fin (q + 1)))}
    (hΔ : IsCompressed Δ) : IsCompressed (delLast Δ) :=
  (isCompressed_def _).mpr fun l ↦ by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · exact isInitSeg_zero _
    · have h := facesOfCard_delLast_linkLast_of_isCompressed hl hΔ
      by_cases hle : Δ.faceCount l ≤ q.choose l
      · rw [(h.1 hle).1]; exact isInitSeg_colexInitSeg q l _
      · rw [(h.2 (by omega)).1, ← colexInitSeg_choose q l]; exact isInitSeg_colexInitSeg q l _

private lemma isCompressed_linkLast {q : ℕ} {Δ : LowerSet (Finset (Fin (q + 1)))}
    (hΔ : IsCompressed Δ) : IsCompressed (linkLast Δ) :=
  (isCompressed_def _).mpr fun l ↦ by
    have h := facesOfCard_delLast_linkLast_of_isCompressed (by omega : 1 ≤ l + 1) hΔ
    rw [Nat.add_sub_cancel] at h
    by_cases hle : Δ.faceCount (l + 1) ≤ q.choose (l + 1)
    · rw [(h.1 hle).2]; exact Finset.Colex.isInitSeg_empty
    · rw [(h.2 (by omega)).2]; exact isInitSeg_colexInitSeg q l _

private lemma facesOfCard_eq_powersetCard_of_faceCount_eq_choose {q m : ℕ}
    {Δ : LowerSet (Finset (Fin q))} (h : Δ.faceCount m = q.choose m) :
    Δ.facesOfCard m = (Finset.univ : Finset (Fin q)).powersetCard m :=
  Finset.eq_of_subset_of_card_le
    (fun σ hσ ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ σ, (LowerSet.mem_facesOfCard.mp hσ).2⟩)
    (by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      ← LowerSet.faceCount_def, h])

private lemma mem_of_card_le_of_faceCount_eq_choose {q m : ℕ} {Δ : LowerSet (Finset (Fin q))}
    (hm : m ≤ q) (h : Δ.faceCount m = q.choose m) {τ : Finset (Fin q)} (hτ : τ.card ≤ m) :
    τ ∈ Δ := by
  have hcard_sdiff : m - τ.card ≤ (Finset.univ \ τ).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ τ), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hcard_sdiff
  have hdisj : Disjoint τ A := Finset.disjoint_right.mpr fun x hxA hxτ ↦
    (Finset.mem_sdiff.mp (hAsub hxA)).2 hxτ
  have hmem : τ ∪ A ∈ Δ.facesOfCard m := by
    rw [facesOfCard_eq_powersetCard_of_faceCount_eq_choose h, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisj, hAcard]; omega⟩
  exact Δ.lower Finset.subset_union_left (LowerSet.mem_facesOfCard.mp hmem).1

private lemma linkLast_card_le_of_isCompressed {q n i : ℕ} (hnq : n ≤ q)
    {Δ : LowerSet (Finset (Fin (q + 1)))} (hΔ : IsCompressed Δ)
    (hbound : ∀ τ ∈ Δ, (τ.card : ℤ) ≤ (n : ℤ))
    (hind : indegStat q (fVec (delLast Δ)) = i + 1) :
    ∀ σ ∈ linkLast Δ, (σ.card : ℤ) ≤ (i : ℤ) - 1 := by
  intro σ hσ
  have hins : insert (Fin.last q) (σ.map Fin.castSuccEmb) ∈ Δ := mem_linkLast_iff.mp hσ
  have hins_card : (insert (Fin.last q) (σ.map Fin.castSuccEmb)).card = σ.card + 1 := by
    rw [Finset.card_insert_of_notMem (last_notMem_map_castSucc σ), Finset.card_map]
  have hsq : σ.card + 1 ≤ q := (show σ.card + 1 ≤ n by have := hbound _ hins; omega).trans hnq
  have hlink_pos : 0 < (linkLast Δ).faceCount σ.card := by
    rw [LowerSet.faceCount_def]
    exact Finset.card_pos.mpr ⟨σ, LowerSet.mem_facesOfCard.mpr ⟨hσ, rfl⟩⟩
  have hpair := facesOfCard_delLast_linkLast_of_isCompressed (by omega : 1 ≤ σ.card + 1) hΔ
  rw [Nat.add_sub_cancel] at hpair
  have hgt : q.choose (σ.card + 1) < Δ.faceCount (σ.card + 1) := by
    by_contra hle
    have hempty := (hpair.1 (by omega)).2
    rw [LowerSet.faceCount_def, hempty, Finset.card_empty] at hlink_pos; omega
  have hdel_full : (delLast Δ).faceCount (σ.card + 1) = q.choose (σ.card + 1) := by
    rw [LowerSet.faceCount_def, (hpair.2 (by omega)).1, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  have hlt_ind : σ.card + 1 < indegStat q (fVec (delLast Δ)) := by
    rw [lt_indegStat_iff hsq]
    intro r hr; rw [fVec_apply_natCast]
    have hfaces : (delLast Δ).facesOfCard r = (Finset.univ : Finset (Fin q)).powersetCard r := by
      ext τ; simp only [LowerSet.mem_facesOfCard, Finset.mem_powersetCard, Finset.subset_univ,
        true_and]
      exact ⟨fun h ↦ h.2,
        fun hc ↦ ⟨mem_of_card_le_of_faceCount_eq_choose hsq hdel_full (hc ▸ hr), hc⟩⟩
    rw [LowerSet.faceCount_def, hfaces, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  omega

private lemma indegStat_eq_linkLast_succ {q i : ℕ} (hiq : i ≤ q)
    {Δ : LowerSet (Finset (Fin (q + 1)))}
    (hind0 : indegStat q (fVec (delLast Δ)) = i + 1)
    (hbound1 : ∀ σ ∈ linkLast Δ, (σ.card : ℤ) ≤ (i : ℤ) - 1) :
    indegStat (q + 1) (fVec Δ) = indegStat q (fVec (linkLast Δ)) + 1 := by
  set r : ℕ := indegStat q (fVec (linkLast Δ))
  have hri : r ≤ i := by
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have hbot : linkLast Δ = ⊥ :=
        SetLike.ext fun σ ↦ ⟨fun hσ ↦ by have := hbound1 σ hσ; omega, False.elim⟩
      dsimp only [r]; rw [hbot, fVec_bot, indegStat_zero]
    · have hmem : fVec (linkLast Δ) ∈ FSetGen (i - 1) q := by
        rw [FSetGen_def, mem_FSetGenInt_fVec_iff]
        intro σ hσ; have := hbound1 σ hσ; omega
      have := indegStat_le_of_mem_FSetGen hmem; omega
  have hrq : r ≤ q := hri.trans hiq
  rw [indegStat_eq_iff (by omega : r + 1 ≤ q + 1)]
  constructor
  · intro l hl
    rcases Nat.eq_zero_or_pos l with rfl | hlpos
    · have h0 := (le_indegStat_iff (by omega : i + 1 ≤ q + 1)).mp hind0.ge 0 (by omega)
      rw [fVec_apply_natCast] at h0 ⊢; rw [← faceCount_zero_delLast]; simpa using h0
    · have h0 := (le_indegStat_iff (by omega : i + 1 ≤ q + 1)).mp hind0.ge l (by omega)
      have h1 := (le_indegStat_iff (by omega : r ≤ q + 1)).mp le_rfl (l - 1) (by omega)
      rw [fVec_apply_natCast] at h0 h1 ⊢
      rw [faceCount_eq_delLast_add_linkLast hlpos Δ]
      have hpas : (q + 1).choose l = q.choose (l - 1) + q.choose l := by
        obtain ⟨m, hm⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
        subst hm; exact Nat.choose_succ_succ q m
      omega
  · have hlt1 := ((indegStat_eq_iff hrq).mp rfl).2
    have hle0 := fVec_le_choose (delLast Δ) (r + 1)
    rw [fVec_apply_natCast] at hlt1 hle0 ⊢
    have hpas : (q + 1).choose (r + 1) = q.choose r + q.choose (r + 1) := Nat.choose_succ_succ q r
    rw [faceCount_eq_delLast_add_linkLast (by omega : 1 ≤ r + 1) Δ, Nat.add_sub_cancel, hpas]
    omega

private lemma isCompressed_glueLast {q i : ℕ} (hiq : i ≤ q)
    {Δ₀ Δ₁ : LowerSet (Finset (Fin q))} (h₀ : IsCompressed Δ₀) (h₁ : IsCompressed Δ₁)
    (hind0 : indegStat q (fVec Δ₀) = i + 1)
    (hbound1 : ∀ σ ∈ Δ₁, (σ.card : ℤ) ≤ (i : ℤ) - 1) (hsub : Δ₁ ≤ Δ₀) :
    IsCompressed (glueLast Δ₀ Δ₁ hsub) := by
  set Δ := glueLast Δ₀ Δ₁ hsub
  have hdel : delLast Δ = Δ₀ := delLast_glueLast hsub
  have hlink : linkLast Δ = Δ₁ := linkLast_glueLast hsub
  rw [isCompressed_def]; intro l
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact isInitSeg_zero Δ
  · rw [facesOfCard_eq_delLast_union_linkLast hl Δ, hdel, hlink]
    by_cases hli : l ≤ i
    · have hfull0 : Δ₀.faceCount l = q.choose l := by
        have hge := (le_indegStat_iff (by omega : i + 1 ≤ q + 1)).mp hind0.ge l (by omega)
        have hle := fVec_le_choose Δ₀ l; rw [fVec_apply_natCast] at hge hle; omega
      have h1le : Δ₁.faceCount (l - 1) ≤ q.choose (l - 1) := by
        have := fVec_le_choose Δ₁ (l - 1); rw [fVec_apply_natCast] at this; exact_mod_cast this
      have hpas : (q + 1).choose l = q.choose (l - 1) + q.choose l := by
        obtain ⟨m, hm⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
        subst hm; exact Nat.choose_succ_succ q m
      have heq := colexInitSeg_succ_of_ge hl (Nat.le_add_right (q.choose l) _)
        (by omega : q.choose l + Δ₁.faceCount (l - 1) ≤ (q + 1).choose l)
      rw [Nat.add_sub_cancel_left] at heq
      rw [facesOfCard_eq_powersetCard_of_faceCount_eq_choose hfull0,
        facesOfCard_eq_colexInitSeg_of_isCompressed h₁ (l - 1), ← heq]
      exact isInitSeg_colexInitSeg (q + 1) l _
    · have h1empty : Δ₁.facesOfCard (l - 1) = ∅ := by
        ext σ; simp only [LowerSet.mem_facesOfCard, Finset.notMem_empty, iff_false, not_and]
        intro hσ hc; have := hbound1 σ hσ; omega
      have h0le : Δ₀.faceCount l ≤ q.choose l := by
        have := fVec_le_choose Δ₀ l; rw [fVec_apply_natCast] at this; exact_mod_cast this
      rw [h1empty, Finset.image_empty, Finset.union_empty,
        facesOfCard_eq_colexInitSeg_of_isCompressed h₀ l, ← colexInitSeg_succ_of_le h0le]
      exact isInitSeg_colexInitSeg (q + 1) l _

/-- Linusson's recursion for $E^p(n, k)$ when $1 \le n < p$ and $0 \le k \le n$
(`thm-linusson`, `eq:auto-9`). -/
theorem linussonE_rec_lt {p n k : ℕ} (hn1 : 1 ≤ n) (hnp : n < p) (hkn : k ≤ n) :
    linussonE p (n : ℤ) (k : ℤ) =
      ∑ i ∈ Finset.Icc k n,
        linussonE (p - 1) (n : ℤ) (i : ℤ) *
          linussonE (p - 1) ((i : ℤ) - 1) ((k : ℤ) - 1) := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  subst hq
  have hnq : n ≤ q := by omega
  simp only [Nat.add_sub_cancel]
  rw [linussonE_of_ge (q + 1) (by omega) (by omega)]
  let A : ℕ → Finset (ℤ →₀ ℤ) := fun i ↦
    (FSetGenInt (n : ℤ) q).filter (fun s₀ ↦ (indegStat q s₀ : ℤ) = (i : ℤ) + 1)
  let B : ℕ → Finset (ℤ →₀ ℤ) := fun i ↦
    (FSetGenInt ((i : ℤ) - 1) q).filter (fun s₁ ↦ (indegStat q s₁ : ℤ) = ((k : ℤ) - 1) + 1)
  have hrhs : ∑ i ∈ Finset.Icc k n,
        linussonE q (n : ℤ) (i : ℤ) * linussonE q ((i : ℤ) - 1) ((k : ℤ) - 1) =
      ((Finset.Icc k n).sigma (fun i ↦ A i ×ˢ B i)).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [Finset.card_product, linussonE_of_ge q (by omega) (by omega),
      linussonE_of_ge q (by omega) (by omega)]
  rw [hrhs]
  refine Finset.card_bij
    (fun s _ ↦
      ⟨indegStat q (fVec (delLast (compressedIdeal (q + 1) s))) - 1,
        (fVec (delLast (compressedIdeal (q + 1) s)),
          fVec (linkLast (compressedIdeal (q + 1) s)))⟩)
    ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter] at hs
    have hsF : s ∈ FSet (q + 1) := (mem_FSetGenInt_iff.mp hs.1).1
    set Δ := compressedIdeal (q + 1) s
    have hΔc : IsCompressed Δ := isCompressed_compressedIdeal (q + 1) s
    have hΔf : fVec Δ = s := fVec_compressedIdeal hsF
    have hΔb : ∀ τ ∈ Δ, (τ.card : ℤ) ≤ (n : ℤ) := mem_FSetGenInt_fVec_iff.mp (hΔf.symm ▸ hs.1)
    have hind0_pos : 1 ≤ indegStat q (fVec (delLast Δ)) := by
      by_contra hlt
      have hzero : fVec (delLast Δ) = 0 :=
        (indegStat_eq_zero_iff_eq_zero (mem_FSet_iff.mpr ⟨delLast Δ, rfl⟩)).mp (by omega)
      have h0 : Δ.faceCount 0 = 0 := by
        rw [← faceCount_zero_delLast]
        have hfv := fVec_apply_natCast (delLast Δ) 0
        rw [hzero] at hfv; simpa using hfv.symm
      have hs0 : s = 0 := by rw [← hΔf, LowerSet.faceCount_zero_eq_zero_iff.mp h0, fVec_bot]
      have hind := hs.2; rw [hs0, indegStat_zero] at hind; omega
    have hdel_mem : fVec (delLast Δ) ∈ FSetGenInt (n : ℤ) q :=
      mem_FSetGenInt_fVec_iff.mpr fun σ hσ ↦ by
        simpa using hΔb (σ.map Fin.castSuccEmb) (mem_delLast_iff.mp hσ)
    have hind0_le : indegStat q (fVec (delLast Δ)) ≤ n + 1 :=
      indegStat_le_of_mem_FSetGen (FSetGen_def n q ▸ hdel_mem)
    set i : ℕ := indegStat q (fVec (delLast Δ)) - 1
    have hi_eq : indegStat q (fVec (delLast Δ)) = i + 1 := by omega
    have hlink_b : ∀ σ ∈ linkLast Δ, (σ.card : ℤ) ≤ (i : ℤ) - 1 :=
      linkLast_card_le_of_isCompressed hnq hΔc hΔb hi_eq
    have hind_rel := indegStat_eq_linkLast_succ (by omega : i ≤ q) hi_eq hlink_b
    have hind1 : indegStat q (fVec (linkLast Δ)) = k := by
      have := hs.2; rw [← hΔf, hind_rel] at this; omega
    have hki : k ≤ i := by
      rcases Nat.eq_zero_or_pos i with hi0 | hipos
      · have hbot : linkLast Δ = ⊥ :=
          SetLike.ext fun σ ↦ ⟨fun hσ ↦ by have := hlink_b σ hσ; omega, False.elim⟩
        rw [hbot, fVec_bot, indegStat_zero] at hind1; omega
      · have hmem' : fVec (linkLast Δ) ∈ FSetGen (i - 1) q := by
          rw [FSetGen_def, mem_FSetGenInt_fVec_iff]; intro σ hσ; have := hlink_b σ hσ; omega
        have := indegStat_le_of_mem_FSetGen hmem'; omega
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product]
    dsimp only [A, B]
    exact ⟨⟨hki, by omega⟩, Finset.mem_filter.mpr ⟨hdel_mem, by omega⟩,
      Finset.mem_filter.mpr ⟨mem_FSetGenInt_fVec_iff.mpr hlink_b, by omega⟩⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    have hs₁F := (mem_FSetGenInt_iff.mp (Finset.mem_filter.mp hs₁).1).1
    have hs₂F := (mem_FSetGenInt_iff.mp (Finset.mem_filter.mp hs₂).1).1
    have hpair :
        (fVec (delLast (compressedIdeal (q + 1) s₁)),
          fVec (linkLast (compressedIdeal (q + 1) s₁))) =
        (fVec (delLast (compressedIdeal (q + 1) s₂)),
          fVec (linkLast (compressedIdeal (q + 1) s₂))) := by
      simpa using congrArg Sigma.snd heq
    have hΔeq := ext_delLast_linkLast
      (eq_of_isCompressed_of_fVec_eq
        (isCompressed_delLast (isCompressed_compressedIdeal (q + 1) s₁))
        (isCompressed_delLast (isCompressed_compressedIdeal (q + 1) s₂))
        (congrArg Prod.fst hpair))
      (eq_of_isCompressed_of_fVec_eq
        (isCompressed_linkLast (isCompressed_compressedIdeal (q + 1) s₁))
        (isCompressed_linkLast (isCompressed_compressedIdeal (q + 1) s₂))
        (congrArg Prod.snd hpair))
    rw [← fVec_compressedIdeal hs₁F, ← fVec_compressedIdeal hs₂F, hΔeq]
  · intro ⟨i, (s₀, s₁)⟩ hmem
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product] at hmem
    dsimp only [A, B] at hmem
    rw [Finset.mem_filter, Finset.mem_filter] at hmem
    obtain ⟨⟨hki, hin⟩, ⟨hs₀_int, hs₀_ind⟩, ⟨hs₁_int, hs₁_ind⟩⟩ := hmem
    set Δ₀ := compressedIdeal q s₀
    set Δ₁ := compressedIdeal q s₁
    have hΔ₀f : fVec Δ₀ = s₀ := fVec_compressedIdeal (mem_FSetGenInt_iff.mp hs₀_int).1
    have hΔ₁f : fVec Δ₁ = s₁ := fVec_compressedIdeal (mem_FSetGenInt_iff.mp hs₁_int).1
    have hΔ₀b : ∀ σ ∈ Δ₀, (σ.card : ℤ) ≤ (n : ℤ) := mem_FSetGenInt_fVec_iff.mp (hΔ₀f.symm ▸ hs₀_int)
    have hΔ₁b : ∀ σ ∈ Δ₁, (σ.card : ℤ) ≤ (i : ℤ) - 1 :=
      mem_FSetGenInt_fVec_iff.mp (hΔ₁f.symm ▸ hs₁_int)
    have hind0 : indegStat q (fVec Δ₀) = i + 1 := by rw [hΔ₀f]; omega
    have hiq : i ≤ q := hin.trans hnq
    have hsub : Δ₁ ≤ Δ₀ := fun σ hσ ↦ by
      have hfull : Δ₀.faceCount i = q.choose i := by
        have hge := (le_indegStat_iff (by omega : i + 1 ≤ q + 1)).mp hind0.ge i (by omega)
        have hle := fVec_le_choose Δ₀ i; rw [fVec_apply_natCast] at hge hle; omega
      exact mem_of_card_le_of_faceCount_eq_choose hiq hfull (by have := hΔ₁b σ hσ; omega)
    set Δ := glueLast Δ₀ Δ₁ hsub
    have hΔc : IsCompressed Δ := isCompressed_glueLast hiq
      (isCompressed_compressedIdeal q s₀) (isCompressed_compressedIdeal q s₁) hind0 hΔ₁b hsub
    have hdel : delLast Δ = Δ₀ := delLast_glueLast hsub
    have hlink : linkLast Δ = Δ₁ := linkLast_glueLast hsub
    have hΔb : ∀ τ ∈ Δ, (τ.card : ℤ) ≤ (n : ℤ) := fun τ hτ ↦ by
      rw [mem_glueLast_iff] at hτ
      by_cases hlast : Fin.last q ∈ τ
      · simp only [hlast, ↓reduceIte] at hτ
        have hc := congrArg Finset.card (insert_last_map_projLast_of_mem hlast)
        rw [Finset.card_insert_of_notMem (last_notMem_map_castSucc _), Finset.card_map] at hc
        have := hΔ₁b (projLast τ) hτ; omega
      · simp only [hlast, ↓reduceIte] at hτ
        have hc := congrArg Finset.card (map_castSucc_projLast_of_notMem hlast)
        rw [Finset.card_map] at hc; have := hΔ₀b (projLast τ) hτ; omega
    have hindΔ : indegStat (q + 1) (fVec Δ) = k + 1 := by
      have h := indegStat_eq_linkLast_succ hiq (hdel.symm ▸ hind0) (hlink.symm ▸ hΔ₁b)
      rw [h, hlink, hΔ₁f]; omega
    refine ⟨fVec Δ, Finset.mem_filter.mpr ⟨mem_FSetGenInt_fVec_iff.mpr hΔb, by omega⟩, ?_⟩
    have hcomp_eq : compressedIdeal (q + 1) (fVec Δ) = Δ :=
      (eq_compressedIdeal_of_isCompressed hΔc).symm
    refine Sigma.ext ?_ ?_
    · dsimp only; rw [hcomp_eq, hdel, hind0]; omega
    · simp only [heq_eq_eq, hcomp_eq, hdel, hlink, hΔ₀f, hΔ₁f]

private lemma sum_Icc_neg_one_natCast {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℤ → M) :
    ∑ x ∈ Finset.Icc (-1 : ℤ) (n : ℤ), f x =
      f (-1) + ∑ k ∈ Finset.range (n + 1), f (k : ℤ) := by
  have hsplit : Finset.Icc (-1 : ℤ) (n : ℤ) =
      insert (-1 : ℤ) ((Finset.range (n + 1)).image (Nat.cast : ℕ → ℤ)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hx ↦ ?_⟩
    · by_cases hx : x = -1
      · exact Or.inl hx
      · exact Or.inr ⟨x.toNat, by omega, Int.toNat_of_nonneg (by omega)⟩
    · rcases hx with rfl | ⟨k, hkn, rfl⟩ <;> omega
  have hnotmem : (-1 : ℤ) ∉ (Finset.range (n + 1)).image (Nat.cast : ℕ → ℤ) := by
    simp only [Finset.mem_image, not_exists, not_and]; intro k _; omega
  rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]

/-- Linusson's recursion for $F^p(n)$ when $1 \le n < p$ (`thm-linusson`, `eq:auto-8`). -/
theorem linussonF_rec_lt {p n : ℕ} (hn1 : 1 ≤ n) (hnp : n < p) :
    linussonF p (n : ℤ) =
      1 + ∑ i ∈ Finset.Icc 0 n,
        linussonE (p - 1) (n : ℤ) (i : ℤ) * linussonF (p - 1) ((i : ℤ) - 1) := by
  rw [linussonF_eq_sum_linussonE (by omega), sum_Icc_neg_one_natCast,
    linussonE_neg_one_right (by omega)]
  congr 1
  have hrange : Finset.range (n + 1) = Finset.Icc 0 n := by
    ext k; simp only [Finset.mem_range, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_congr rfl fun k hk ↦ linussonE_rec_lt hn1 hnp (Finset.mem_Icc.mp hk).2]
  let f : ℕ → ℕ → ℕ := fun i k ↦
    linussonE (p - 1) (n : ℤ) (i : ℤ) * linussonE (p - 1) ((i : ℤ) - 1) ((k : ℤ) - 1)
  have hswap : ∑ k ∈ Finset.Icc 0 n, ∑ i ∈ Finset.Icc k n, f i k =
      ∑ i ∈ Finset.Icc 0 n, ∑ k ∈ Finset.Icc 0 i, f i k := by
    have h1 : ∀ k ∈ Finset.Icc 0 n, ∑ i ∈ Finset.Icc k n, f i k =
        ∑ i ∈ Finset.Icc 0 n, if k ≤ i then f i k else 0 := fun k _ ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    have h2 : ∀ i ∈ Finset.Icc 0 n, ∑ k ∈ Finset.Icc 0 i, f i k =
        ∑ k ∈ Finset.Icc 0 n, if k ≤ i then f i k else 0 := fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi ↦ (h2 i hi).symm
  rw [hswap]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  dsimp only [f]
  rw [← Finset.mul_sum, linussonF_eq_sum_linussonE (by omega)]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ (k : ℤ) - 1)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega) (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨(j + 1).toNat, by rw [Finset.mem_Icc] at hj ⊢; omega, by
      rw [Finset.mem_Icc] at hj; omega⟩)
    (fun _ _ ↦ rfl)

/-- Forward-difference form of Linusson's recursion for $E^p(n, k)$ when $1 \le n \le p$ and
$k < n$: $E^{p+1}(n, k) = E^p(n, k) + \sum_{i=k+1}^{n} E^p(n, i) E^p(i - 1, k - 1)$. -/
theorem linussonE_succ_eq_add_sum {p n k : ℕ} (hn1 : 1 ≤ n) (hnp : n ≤ p) (hkn : k < n) :
    linussonE (p + 1) (n : ℤ) (k : ℤ) =
      linussonE p (n : ℤ) (k : ℤ) +
        ∑ i ∈ Finset.Icc (k + 1) n,
          linussonE p (n : ℤ) (i : ℤ) * linussonE p ((i : ℤ) - 1) ((k : ℤ) - 1) := by
  have hrec := linussonE_rec_lt (p := p + 1) hn1 (by omega) hkn.le
  simp only [Nat.add_sub_cancel] at hrec
  rw [hrec]
  have hsplit : Finset.Icc k n = insert k (Finset.Icc (k + 1) n) :=
    Finset.ext fun i ↦ by simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), linussonE_self (by omega) (by omega), mul_one]

/-! ### Discrete Antidifferentiation on `Polynomial ℚ` -/

private lemma coeff_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  refine Finset.induction_on s (by simp) fun a t ha ih ↦ ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (x : ℚ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma coeff_X_add_one_pow (m j : ℕ) :
    ((Polynomial.X + 1 : Polynomial ℚ) ^ m).coeff j = if j ≤ m then (m.choose j : ℚ) else 0 := by
  rw [add_pow, coeff_finset_sum_poly]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (Polynomial.X ^ k * (1 : Polynomial ℚ) ^ (m - k) * (m.choose k : Polynomial ℚ)).coeff j =
        if j = k then (m.choose k : ℚ) else 0 := fun k _ ↦ by
    rw [one_pow, mul_one, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm]
  by_cases hjm : j ≤ m
  · simp [hjm, Finset.mem_range.mpr (by omega : j < m + 1)]
  · simp only [hjm, ↓reduceIte]
    exact Finset.sum_eq_zero fun k hk ↦ by
      have := Finset.mem_range.mp hk; simp [show j ≠ k by omega]

/-- Discrete antidifferentiation on `Polynomial ℚ`: every nonzero polynomial $Q \in \mathbb{Q}[X]$
admits a discrete antiderivative $R \in \mathbb{Q}[X]$ satisfying $R(x + 1) - R(x) = Q(x)$ for
all $x \in \mathbb{Q}$, with $\deg R = \deg Q + 1$ and
$\mathrm{lc}(R) = \mathrm{lc}(Q) / (\deg Q + 1)$. -/
theorem exists_poly_antidiff (Q : Polynomial ℚ) (hQ : Q ≠ 0) :
    ∃ R : Polynomial ℚ,
      (∀ x : ℚ, R.eval (x + 1) - R.eval x = Q.eval x) ∧
      R.natDegree = Q.natDegree + 1 ∧
      R.leadingCoeff = Q.leadingCoeff / ((Q.natDegree + 1 : ℕ) : ℚ) := by
  have hmain : ∀ d : ℕ, ∀ Q : Polynomial ℚ, Q ≠ 0 → Q.natDegree = d →
      ∃ R : Polynomial ℚ,
        (∀ x : ℚ, R.eval (x + 1) - R.eval x = Q.eval x) ∧
        R.natDegree = d + 1 ∧
        R.leadingCoeff = Q.leadingCoeff / ((d + 1 : ℕ) : ℚ) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro Q hQ hd
      let D : Polynomial ℚ := (Polynomial.X + 1) ^ (d + 1) - Polynomial.X ^ (d + 1)
      have hD_eval : ∀ x : ℚ, D.eval x = (x + 1) ^ (d + 1) - x ^ (d + 1) := fun x ↦ by simp [D]
      have hD_coeff_gt : ∀ j : ℕ, d < j → D.coeff j = 0 := fun j hj ↦ by
        dsimp only [D]; rw [Polynomial.coeff_sub, coeff_X_add_one_pow, Polynomial.coeff_X_pow]
        by_cases hjeq : j = d + 1
        · subst hjeq; simp
        · simp [show ¬(j ≤ d + 1) by omega, hjeq]
      have hD_coeff_d : D.coeff d = ((d + 1 : ℕ) : ℚ) := by
        dsimp only [D]; rw [Polynomial.coeff_sub, coeff_X_add_one_pow, Polynomial.coeff_X_pow]
        simp [Nat.le_succ d, Nat.choose_succ_self_right]
      let c : ℚ := Q.leadingCoeff / ((d + 1 : ℕ) : ℚ)
      have hc_ne : c ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ)
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))
      let Q' : Polynomial ℚ := Q - Polynomial.C c * D
      have hQ'_coeff : ∀ j : ℕ, d ≤ j → Q'.coeff j = 0 := fun j hj ↦ by
        dsimp only [Q']; rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rcases eq_or_lt_of_le hj with rfl | hlt
        · rw [← hd, Polynomial.coeff_natDegree, hd, hD_coeff_d]
          dsimp only [c]
          have hne : ((d + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
          field_simp; ring
        · rw [hD_coeff_gt j hlt, mul_zero, sub_zero]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (hd ▸ hlt)
      by_cases hQ' : Q' = 0
      · refine ⟨Polynomial.C c * Polynomial.X ^ (d + 1), fun x ↦ ?_,
          Polynomial.natDegree_C_mul_X_pow (d + 1) c hc_ne,
          Polynomial.leadingCoeff_C_mul_X_pow c (d + 1)⟩
        rw [sub_eq_zero.mp hQ']
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          hD_eval]
        ring
      · have hlt : Q'.natDegree < d := by
          by_contra hge
          exact Polynomial.leadingCoeff_ne_zero.mpr hQ' (hQ'_coeff Q'.natDegree (by omega))
        obtain ⟨R', hR'_diff, hR'_deg, _⟩ := ih Q'.natDegree hlt Q' hQ' rfl
        let M : Polynomial ℚ := Polynomial.C c * Polynomial.X ^ (d + 1)
        have hM_deg : M.natDegree = d + 1 := Polynomial.natDegree_C_mul_X_pow (d + 1) c hc_ne
        have hdeg_lt : R'.natDegree < M.natDegree := by omega
        refine ⟨M + R', fun x ↦ ?_,
          (Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg_lt).trans hM_deg,
          (Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hdeg_lt)).trans
            (Polynomial.leadingCoeff_C_mul_X_pow c (d + 1))⟩
        have hQeq : Q.eval x = (Polynomial.C c * D).eval x + Q'.eval x := by
          dsimp only [Q']; simp only [Polynomial.eval_sub]; ring
        rw [hQeq, ← hR'_diff x]
        simp only [M, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, hD_eval]
        ring
  exact hmain Q.natDegree Q hQ rfl

/-- Polynomial interpolation from a polynomial forward difference: if
$(f(p + 1) : \mathbb{Q}) - (f(p) : \mathbb{Q}) = Q(p)$ for all $p \ge n_0$ with $Q \ne 0$ and
$\mathrm{lc}(Q) > 0$, then $f(p)$ agrees with a polynomial $P \in \mathbb{Q}[X]$ for all
$p \ge n_0$, with $\deg P = \deg Q + 1$ and
$\mathrm{lc}(P) = \mathrm{lc}(Q) / (\deg Q + 1) > 0$. -/
theorem exists_poly_of_finite_diff (f : ℕ → ℕ) (n₀ : ℕ) (Q : Polynomial ℚ) (hQ : Q ≠ 0)
    (hQ_pos : 0 < Q.leadingCoeff)
    (hdiff : ∀ p : ℕ, n₀ ≤ p → (f (p + 1) : ℚ) - (f p : ℚ) = Q.eval (p : ℚ)) :
    ∃ P : Polynomial ℚ,
      (∀ p : ℕ, n₀ ≤ p → P.eval (p : ℚ) = (f p : ℚ)) ∧
      P.natDegree = Q.natDegree + 1 ∧
      P.leadingCoeff = Q.leadingCoeff / ((Q.natDegree + 1 : ℕ) : ℚ) ∧
      0 < P.leadingCoeff := by
  obtain ⟨R, hR_diff, hR_deg, hR_lc⟩ := exists_poly_antidiff Q hQ
  let c₀ : ℚ := (f n₀ : ℚ) - R.eval (n₀ : ℚ)
  let P : Polynomial ℚ := R + Polynomial.C c₀
  have hlt : (Polynomial.C c₀).natDegree < R.natDegree := by
    rw [Polynomial.natDegree_C, hR_deg]; exact Nat.succ_pos _
  have hPlc : P.leadingCoeff = Q.leadingCoeff / ((Q.natDegree + 1 : ℕ) : ℚ) :=
    (Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hlt)).trans hR_lc
  refine ⟨P, fun p hp ↦ ?_,
    (Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt).trans hR_deg,
    hPlc, hPlc ▸ div_pos hQ_pos (Nat.cast_pos.mpr (Nat.succ_pos _))⟩
  induction p, hp using Nat.le_induction with
  | base => simp only [P, c₀, Polynomial.eval_add, Polynomial.eval_C]; ring
  | succ k hk ih =>
    have hd := hdiff k hk
    have hRd := hR_diff (k : ℚ)
    simp only [P, Polynomial.eval_add, Polynomial.eval_C, Nat.cast_add, Nat.cast_one] at ih ⊢
    linarith

private lemma poly_eq_of_eval_eq_nat_ge {P₁ P₂ : Polynomial ℚ} (n₀ : ℕ)
    (h : ∀ p : ℕ, n₀ ≤ p → P₁.eval (p : ℚ) = P₂.eval (p : ℚ)) : P₁ = P₂ := by
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hsub : Set.range (fun k : ℕ ↦ ((n₀ + k : ℕ) : ℚ)) ⊆ {x : ℚ | (P₁ - P₂).IsRoot x} := by
    rintro x ⟨k, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
    exact h (n₀ + k) (Nat.le_add_right n₀ k)
  refine Set.Infinite.mono hsub (Set.infinite_range_of_injective fun k₁ k₂ heq ↦ ?_)
  have : n₀ + k₁ = n₀ + k₂ := Nat.cast_injective heq; omega

private lemma poly_add_sum_natDegree_leadingCoeff {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℚ) (P : Polynomial ℚ)
    (hlt : ∀ i ∈ s, (f i).natDegree < P.natDegree) :
    (P + ∑ i ∈ s, f i).natDegree = P.natDegree ∧
    (P + ∑ i ∈ s, f i).leadingCoeff = P.leadingCoeff := by
  by_cases hs : s = ∅
  · subst hs; simp
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    have hPpos : 1 ≤ P.natDegree := by have := hlt i₀ hi₀; omega
    have hsum_le : (∑ i ∈ s, f i).natDegree ≤ P.natDegree - 1 :=
      Polynomial.natDegree_sum_le_of_forall_le s f fun i hi ↦ by have := hlt i hi; omega
    have hsum_lt : (∑ i ∈ s, f i).natDegree < P.natDegree := by omega
    exact ⟨Polynomial.natDegree_add_eq_left_of_natDegree_lt hsum_lt,
      Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hsum_lt)⟩

/-! ### Polynomiality in $p$ of $E^p(n, k)$, $F^p(n)$, and $|S_n^{(p)}|$ -/

private lemma choose_two_succ (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
  rw [Nat.choose_succ_succ m 1, Nat.choose_one_right, add_comm]

private lemma choose_two_strictMono {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    a.choose 2 < b.choose 2 := by
  induction b with
  | zero => omega
  | succ m ih =>
    rw [choose_two_succ]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
    · omega
    · have := ih hlt; omega

private lemma diffSum_degree_leadingCoeff {n k : ℕ} (hkn : k < n) (P R : ℕ → Polynomial ℚ)
    (hP_deg : ∀ i ∈ Finset.Icc (k + 1) n,
      (P i).natDegree = (n + 1).choose 2 - (i + 1).choose 2)
    (hP_pos : ∀ i ∈ Finset.Icc (k + 1) n, 0 < (P i).leadingCoeff)
    (hR_deg : ∀ i ∈ Finset.Icc (k + 1) n,
      (R i).natDegree = if k = 0 then 0 else i.choose 2 - k.choose 2)
    (hR_pos : ∀ i ∈ Finset.Icc (k + 1) n, 0 < (R i).leadingCoeff) :
    let Q := ∑ i ∈ Finset.Icc (k + 1) n, P i * R i
    Q ≠ 0 ∧
    Q.natDegree = (n + 1).choose 2 - (k + 1).choose 2 - 1 ∧
    Q.leadingCoeff = (P (k + 1)).leadingCoeff * (R (k + 1)).leadingCoeff ∧
    0 < Q.leadingCoeff := by
  intro Q
  have hsplit : Finset.Icc (k + 1) n = insert (k + 1) (Finset.Icc (k + 2) n) :=
    Finset.ext fun i ↦ by simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hQeq : Q = P (k + 1) * R (k + 1) + ∑ i ∈ Finset.Icc (k + 2) n, P i * R i := by
    dsimp only [Q]; rw [hsplit, Finset.sum_insert (by simp)]
  have hterm : ∀ i ∈ Finset.Icc (k + 1) n,
      (P i * R i).natDegree =
        (if k = 0 then (n + 1).choose 2 - (i + 1).choose 2
         else (n + 1).choose 2 - k.choose 2 - i) ∧
      (P i * R i).leadingCoeff = (P i).leadingCoeff * (R i).leadingCoeff ∧
      0 < (P i * R i).leadingCoeff := fun i hi ↦ by
    have hdeg := Polynomial.natDegree_mul
      (Polynomial.leadingCoeff_ne_zero.mp (ne_of_gt (hP_pos i hi)))
      (Polynomial.leadingCoeff_ne_zero.mp (ne_of_gt (hR_pos i hi)))
    have hlc := Polynomial.leadingCoeff_mul (P i) (R i)
    refine ⟨?_, hlc, hlc ▸ mul_pos (hP_pos i hi) (hR_pos i hi)⟩
    rw [hdeg, hP_deg i hi, hR_deg i hi]
    split_ifs with hk0
    · omega
    · rw [Finset.mem_Icc] at hi
      have h1 : k.choose 2 ≤ i.choose 2 := Nat.choose_le_choose 2 (by omega)
      have h2 : (i + 1).choose 2 ≤ (n + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
      have h3 := choose_two_succ i; omega
  have hhead := hterm (k + 1) (Finset.mem_Icc.mpr ⟨le_rfl, hkn⟩)
  have hhead_deg : (P (k + 1) * R (k + 1)).natDegree =
      (n + 1).choose 2 - (k + 1).choose 2 - 1 := by
    rw [hhead.1]
    split_ifs with hk0
    · subst hk0; norm_num
    · have h3 := choose_two_succ k; omega
  have htail_lt : ∀ i ∈ Finset.Icc (k + 2) n,
      (P i * R i).natDegree < (P (k + 1) * R (k + 1)).natDegree := fun i hi ↦ by
    rw [(hterm i (by rw [Finset.mem_Icc] at hi ⊢; omega)).1, hhead_deg]
    rw [Finset.mem_Icc] at hi
    split_ifs with hk0
    · subst hk0
      have h1 : (2 : ℕ).choose 2 < (i + 1).choose 2 := choose_two_strictMono (by omega) (by omega)
      have h2 : (i + 1).choose 2 ≤ (n + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
      have hc1 : (0 + 1).choose 2 = 0 := by norm_num
      have hc2 : (2 : ℕ).choose 2 = 1 := by norm_num
      omega
    · have h1 : k.choose 2 ≤ i.choose 2 := Nat.choose_le_choose 2 (by omega)
      have h2 : (i + 1).choose 2 ≤ (n + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
      have h3 := choose_two_succ i; have h4 := choose_two_succ k; omega
  obtain ⟨hQ_deg, hQ_lc⟩ := poly_add_sum_natDegree_leadingCoeff (Finset.Icc (k + 2) n)
    (fun i ↦ P i * R i) (P (k + 1) * R (k + 1)) htail_lt
  rw [← hQeq] at hQ_deg hQ_lc
  have hQ_pos : 0 < Q.leadingCoeff := hQ_lc ▸ hhead.2.2
  exact ⟨Polynomial.leadingCoeff_ne_zero.mp (ne_of_gt hQ_pos), hQ_deg.trans hhead_deg,
    hQ_lc.trans hhead.2.1, hQ_pos⟩

private lemma diffSum_eval_eq {n k p : ℕ} (hkn : k < n) (hnp : n ≤ p) (P R : ℕ → Polynomial ℚ)
    (hPe : ∀ i ∈ Finset.Icc (k + 1) n, (P i).eval (p : ℚ) = (linussonE p (n : ℤ) (i : ℤ) : ℚ))
    (hRe : ∀ i ∈ Finset.Icc (k + 1) n,
      (R i).eval (p : ℚ) = (linussonE p ((i : ℤ) - 1) ((k : ℤ) - 1) : ℚ)) :
    (linussonE (p + 1) (n : ℤ) (k : ℤ) : ℚ) - (linussonE p (n : ℤ) (k : ℤ) : ℚ) =
      (∑ i ∈ Finset.Icc (k + 1) n, P i * R i).eval (p : ℚ) := by
  have hcast : (linussonE (p + 1) (n : ℤ) (k : ℤ) : ℚ) =
      (linussonE p (n : ℤ) (k : ℤ) : ℚ) +
        ∑ i ∈ Finset.Icc (k + 1) n,
          (linussonE p (n : ℤ) (i : ℤ) : ℚ) *
            (linussonE p ((i : ℤ) - 1) ((k : ℤ) - 1) : ℚ) := by
    exact_mod_cast linussonE_succ_eq_add_sum (by omega : 1 ≤ n) hnp hkn
  have hQev : (∑ i ∈ Finset.Icc (k + 1) n, P i * R i).eval (p : ℚ) =
      ∑ i ∈ Finset.Icc (k + 1) n,
        (linussonE p (n : ℤ) (i : ℤ) : ℚ) * (linussonE p ((i : ℤ) - 1) ((k : ℤ) - 1) : ℚ) := by
    rw [eval_finset_sum_poly]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [Polynomial.eval_mul, hPe i hi, hRe i hi]
  linarith

private theorem exists_linussonEPoly (n : ℕ) :
    ∀ k ≤ n, ∃ P : Polynomial ℚ,
      (∀ p : ℕ, n ≤ p → P.eval (p : ℚ) = (linussonE p (n : ℤ) (k : ℤ) : ℚ)) ∧
      P.natDegree = (n + 1).choose 2 - (k + 1).choose 2 ∧
      0 < P.leadingCoeff := by
  induction n using Nat.strong_induction_on with
  | ind n ih_n =>
    have hinner : ∀ d : ℕ, ∀ k ≤ n, n - k = d →
        ∃ P : Polynomial ℚ,
          (∀ p : ℕ, n ≤ p → P.eval (p : ℚ) = (linussonE p (n : ℤ) (k : ℤ) : ℚ)) ∧
          P.natDegree = (n + 1).choose 2 - (k + 1).choose 2 ∧
          0 < P.leadingCoeff := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih_d =>
        intro k hkn hdk
        rcases eq_or_lt_of_le hkn with rfl | hlt
        · refine ⟨1, fun p hp ↦ ?_, by simp, by simp⟩
          simp [linussonE_self (by omega : -1 ≤ (k : ℤ)) (by omega : (k : ℤ) ≤ (p : ℤ))]
        · have hP_ex : ∀ i ∈ Finset.Icc (k + 1) n,
              ∃ P : Polynomial ℚ,
                (∀ p : ℕ, n ≤ p → P.eval (p : ℚ) = (linussonE p (n : ℤ) (i : ℤ) : ℚ)) ∧
                P.natDegree = (n + 1).choose 2 - (i + 1).choose 2 ∧
                0 < P.leadingCoeff := fun i hi ↦
            ih_d (n - i) (by rw [Finset.mem_Icc] at hi; omega) i (Finset.mem_Icc.mp hi).2 rfl
          let P : ℕ → Polynomial ℚ := fun i ↦
            if h : i ∈ Finset.Icc (k + 1) n then (hP_ex i h).choose else 0
          have hP_spec : ∀ i (hi : i ∈ Finset.Icc (k + 1) n),
              (∀ p : ℕ, n ≤ p → (P i).eval (p : ℚ) = (linussonE p (n : ℤ) (i : ℤ) : ℚ)) ∧
              (P i).natDegree = (n + 1).choose 2 - (i + 1).choose 2 ∧
              0 < (P i).leadingCoeff := fun i hi ↦ by
            simp only [P, hi, ↓reduceDIte]; exact (hP_ex i hi).choose_spec
          have hR_ex : ∀ i ∈ Finset.Icc (k + 1) n,
              ∃ R : Polynomial ℚ,
                (∀ p : ℕ, n ≤ p →
                  R.eval (p : ℚ) = (linussonE p ((i : ℤ) - 1) ((k : ℤ) - 1) : ℚ)) ∧
                R.natDegree = (if k = 0 then 0 else i.choose 2 - k.choose 2) ∧
                0 < R.leadingCoeff := fun i hi ↦ by
            rw [Finset.mem_Icc] at hi
            by_cases hk0 : k = 0
            · subst hk0
              refine ⟨1, fun p _ ↦ ?_, by simp, by simp⟩
              simpa using (congrArg (Nat.cast : ℕ → ℚ)
                (linussonE_neg_one_right (p := p) (m := (i : ℤ) - 1) (by omega))).symm
            · obtain ⟨R, hRe, hRd, hRp⟩ := ih_n (i - 1) (by omega) (k - 1) (by omega)
              refine ⟨R, fun p hp ↦ ?_, ?_, hRp⟩
              · have := hRe p (by omega)
                rwa [show ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 by omega,
                  show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega] at this
              · simp only [hk0, ↓reduceIte]
                rw [hRd, show i - 1 + 1 = i by omega, show k - 1 + 1 = k by omega]
          let R : ℕ → Polynomial ℚ := fun i ↦
            if h : i ∈ Finset.Icc (k + 1) n then (hR_ex i h).choose else 0
          have hR_spec : ∀ i (hi : i ∈ Finset.Icc (k + 1) n),
              (∀ p : ℕ, n ≤ p →
                (R i).eval (p : ℚ) = (linussonE p ((i : ℤ) - 1) ((k : ℤ) - 1) : ℚ)) ∧
              (R i).natDegree = (if k = 0 then 0 else i.choose 2 - k.choose 2) ∧
              0 < (R i).leadingCoeff := fun i hi ↦ by
            simp only [R, hi, ↓reduceDIte]; exact (hR_ex i hi).choose_spec
          let Q : Polynomial ℚ := ∑ i ∈ Finset.Icc (k + 1) n, P i * R i
          obtain ⟨hQ_ne, hQ_deg, _, hQ_pos⟩ := diffSum_degree_leadingCoeff hlt P R
            (fun i hi ↦ (hP_spec i hi).2.1) (fun i hi ↦ (hP_spec i hi).2.2)
            (fun i hi ↦ (hR_spec i hi).2.1) (fun i hi ↦ (hR_spec i hi).2.2)
          obtain ⟨E, hEe, hEd, _, hEp⟩ :=
            exists_poly_of_finite_diff (fun p ↦ linussonE p (n : ℤ) (k : ℤ)) n Q hQ_ne hQ_pos
              fun p hp ↦ diffSum_eval_eq hlt hp P R
                (fun i hi ↦ (hP_spec i hi).1 p hp) (fun i hi ↦ (hR_spec i hi).1 p hp)
          have hlt_c := choose_two_strictMono (by omega : 1 ≤ k + 1) (by omega : k + 1 < n + 1)
          exact ⟨E, hEe, by rw [hEd, hQ_deg]; omega, hEp⟩
    exact fun k hkn ↦ hinner (n - k) k hkn rfl

/-- The unique rational polynomial $P_{n,k}(p) \in \mathbb{Q}[X]$ agreeing with Linusson's count
$E^p(n, k)$ for all $p \ge n$ when $0 \le k \le n$ (Linusson 1999, Theorem 3.3), and `0` for
$k > n$. -/
noncomputable def linussonEPoly (n k : ℕ) : Polynomial ℚ :=
  if h : k ≤ n then (exists_linussonEPoly n k h).choose else 0

/-- Evaluation of `linussonEPoly n k` at every integer $p \ge n$ equals $E^p(n, k)$
(Linusson 1999, Theorem 3.3; `thm-poly-p`). -/
theorem linussonEPoly_eval {n k p : ℕ} (hkn : k ≤ n) (hnp : n ≤ p) :
    (linussonEPoly n k).eval (p : ℚ) = (linussonE p (n : ℤ) (k : ℤ) : ℚ) := by
  simp only [linussonEPoly, hkn, ↓reduceDIte]
  exact (exists_linussonEPoly n k hkn).choose_spec.1 p hnp

/-- Exact degree of `linussonEPoly n k`: $\binom{n + 1}{2} - \binom{k + 1}{2}$
(Linusson 1999, Theorem 3.3; `thm-asymptotics-p`). -/
theorem linussonEPoly_natDegree {n k : ℕ} (hkn : k ≤ n) :
    (linussonEPoly n k).natDegree = (n + 1).choose 2 - (k + 1).choose 2 := by
  simp only [linussonEPoly, hkn, ↓reduceDIte]
  exact (exists_linussonEPoly n k hkn).choose_spec.2.1

/-- Strict positivity of the leading coefficient of `linussonEPoly n k`
(Linusson 1999, Proposition 2.8; `thm-asymptotics-p`). -/
theorem linussonEPoly_leadingCoeff_pos {n k : ℕ} (hkn : k ≤ n) :
    0 < (linussonEPoly n k).leadingCoeff := by
  simp only [linussonEPoly, hkn, ↓reduceDIte]
  exact (exists_linussonEPoly n k hkn).choose_spec.2.2

/-- `linussonEPoly n k` is nonzero for every $k \le n$. -/
theorem linussonEPoly_ne_zero {n k : ℕ} (hkn : k ≤ n) : linussonEPoly n k ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mp (ne_of_gt (linussonEPoly_leadingCoeff_pos hkn))

/-- Uniqueness of `linussonEPoly n k` among polynomials matching $E^p(n, k)$ for all $p \ge n$. -/
theorem linussonEPoly_eq_of_eval {n k : ℕ} (hkn : k ≤ n) {P : Polynomial ℚ}
    (h : ∀ p : ℕ, n ≤ p → P.eval (p : ℚ) = (linussonE p (n : ℤ) (k : ℤ) : ℚ)) :
    P = linussonEPoly n k :=
  poly_eq_of_eval_eq_nat_ge n fun p hp ↦ (h p hp).trans (linussonEPoly_eval hkn hp).symm

/-- Diagonal identity `linussonEPoly n n = 1`. -/
@[simp]
theorem linussonEPoly_self (n : ℕ) : linussonEPoly n n = 1 :=
  (linussonEPoly_eq_of_eval le_rfl fun p hp ↦ by
    simp [linussonE_self (by omega : -1 ≤ (n : ℤ)) (by omega : (n : ℤ) ≤ (p : ℤ))]).symm

/-- Leading coefficient on the diagonal: `(linussonEPoly n n).leadingCoeff = 1`. -/
theorem linussonEPoly_leadingCoeff_self (n : ℕ) : (linussonEPoly n n).leadingCoeff = 1 := by
  rw [linussonEPoly_self, Polynomial.leadingCoeff_one]

private lemma linussonEPoly_leadingCoeff_rec {n k : ℕ} (hkn : k < n) :
    (linussonEPoly n k).leadingCoeff =
      (linussonEPoly n (k + 1)).leadingCoeff *
        (if k = 0 then (1 : ℚ) else (linussonEPoly k (k - 1)).leadingCoeff) /
          (((n + 1).choose 2 - (k + 1).choose 2 : ℕ) : ℚ) := by
  let R : ℕ → Polynomial ℚ := fun i ↦ if k = 0 then 1 else linussonEPoly (i - 1) (k - 1)
  let Q : Polynomial ℚ := ∑ i ∈ Finset.Icc (k + 1) n, linussonEPoly n i * R i
  obtain ⟨hQ_ne, hQ_deg, hQ_lc, hQ_pos⟩ := diffSum_degree_leadingCoeff hkn
    (fun i ↦ linussonEPoly n i) R
    (fun i hi ↦ linussonEPoly_natDegree (Finset.mem_Icc.mp hi).2)
    (fun i hi ↦ linussonEPoly_leadingCoeff_pos (Finset.mem_Icc.mp hi).2)
    (fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; dsimp only [R]; split_ifs with hk0
      · simp
      · rw [linussonEPoly_natDegree (by omega), show i - 1 + 1 = i by omega,
          show k - 1 + 1 = k by omega])
    (fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; dsimp only [R]; split_ifs with hk0
      · simp
      · exact linussonEPoly_leadingCoeff_pos (by omega))
  obtain ⟨E, hEe, _, hElc, _⟩ :=
    exists_poly_of_finite_diff (fun p ↦ linussonE p (n : ℤ) (k : ℤ)) n Q hQ_ne hQ_pos fun p hp ↦
      diffSum_eval_eq hkn hp (fun i ↦ linussonEPoly n i) R
        (fun i hi ↦ linussonEPoly_eval (Finset.mem_Icc.mp hi).2 hp)
        (fun i hi ↦ by
          rw [Finset.mem_Icc] at hi; dsimp only [R]; split_ifs with hk0
          · subst hk0; simp [linussonE_neg_one_right (by omega : -1 ≤ (i : ℤ) - 1)]
          · rw [linussonEPoly_eval (by omega) (by omega),
              show ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 by omega,
              show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega])
  have hlt_c := choose_two_strictMono (by omega : 1 ≤ k + 1) (by omega : k + 1 < n + 1)
  have hRlc : (R (k + 1)).leadingCoeff =
      if k = 0 then 1 else (linussonEPoly k (k - 1)).leadingCoeff := by
    dsimp only [R]; split_ifs <;> simp
  rw [← linussonEPoly_eq_of_eval hkn.le hEe, hElc, hQ_lc, hQ_deg, hRlc,
    show (n + 1).choose 2 - (k + 1).choose 2 - 1 + 1 =
      (n + 1).choose 2 - (k + 1).choose 2 by omega]

/-- Leading-coefficient recursion at $k = 0$: for $n \ge 1$,
$\mathrm{lc}(E^\bullet(n, 0)) = \mathrm{lc}(E^\bullet(n, 1)) / \binom{n + 1}{2}$
(Linusson 1999, Proposition 2.8). -/
theorem linussonEPoly_leadingCoeff_zero {n : ℕ} (hn : 1 ≤ n) :
    (linussonEPoly n 0).leadingCoeff =
      (linussonEPoly n 1).leadingCoeff / ((n + 1).choose 2 : ℚ) := by
  have h := linussonEPoly_leadingCoeff_rec (n := n) (k := 0) hn
  have hc1 : (0 + 1).choose 2 = 0 := by norm_num
  simpa [hc1] using h

/-- Leading-coefficient recursion for $1 \le k < n$:
$\mathrm{lc}(E^\bullet(n, k)) = \mathrm{lc}(E^\bullet(n, k + 1)) \cdot
\mathrm{lc}(E^\bullet(k, k - 1)) / (\binom{n + 1}{2} - \binom{k + 1}{2})$
(Linusson 1999, Proposition 2.8). -/
theorem linussonEPoly_leadingCoeff_succ {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (linussonEPoly n k).leadingCoeff =
      (linussonEPoly n (k + 1)).leadingCoeff * (linussonEPoly k (k - 1)).leadingCoeff /
        (((n + 1).choose 2 - (k + 1).choose 2 : ℕ) : ℚ) := by
  have h := linussonEPoly_leadingCoeff_rec hkn
  have hk0 : k ≠ 0 := by omega
  simpa [hk0] using h

/-- The rational polynomial $F^\bullet(n) \in \mathbb{Q}[X]$ agreeing with Linusson's count
$F^p(n)$ for all $p \ge n$. -/
noncomputable def linussonFPoly (n : ℕ) : Polynomial ℚ :=
  1 + ∑ k ∈ Finset.range (n + 1), linussonEPoly n k

/-- Definitional formula for `linussonFPoly`. -/
lemma linussonFPoly_def (n : ℕ) :
    linussonFPoly n = 1 + ∑ k ∈ Finset.range (n + 1), linussonEPoly n k := by rfl

/-- Evaluation of `linussonFPoly n` at every integer $p \ge n$ equals $F^p(n)$. -/
theorem linussonFPoly_eval {n p : ℕ} (hnp : n ≤ p) :
    (linussonFPoly n).eval (p : ℚ) = (linussonF p (n : ℤ) : ℚ) := by
  rw [linussonFPoly_def, Polynomial.eval_add, Polynomial.eval_one, eval_finset_sum_poly]
  have hsum := linussonF_eq_sum_linussonE (p := p) (m := (n : ℤ)) (by omega)
  rw [sum_Icc_neg_one_natCast, linussonE_neg_one_right (by omega)] at hsum
  have hcast : (linussonF p (n : ℤ) : ℚ) =
      1 + ∑ k ∈ Finset.range (n + 1), (linussonE p (n : ℤ) (k : ℤ) : ℚ) := by
    exact_mod_cast hsum
  rw [hcast]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦
    linussonEPoly_eval (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hnp

private lemma linussonFPoly_natDegree_and_leadingCoeff {n : ℕ} (hn : 1 ≤ n) :
    (linussonFPoly n).natDegree = (n + 1).choose 2 ∧
    (linussonFPoly n).leadingCoeff = (linussonEPoly n 0).leadingCoeff := by
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) :=
    Finset.ext fun k ↦ by simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hFeq : linussonFPoly n =
      linussonEPoly n 0 + (1 + ∑ k ∈ Finset.Icc 1 n, linussonEPoly n k) := by
    rw [linussonFPoly_def, hsplit, Finset.sum_insert (by simp)]; ring
  have hdeg0 : (linussonEPoly n 0).natDegree = (n + 1).choose 2 := by
    rw [linussonEPoly_natDegree (Nat.zero_le n)]; norm_num
  have hpos : 1 ≤ (n + 1).choose 2 := by
    have := choose_two_strictMono (by omega : 1 ≤ 1) (by omega : 1 < n + 1)
    have hc1 : (1 : ℕ).choose 2 = 0 := by norm_num
    omega
  have hsum_le : (∑ k ∈ Finset.Icc 1 n, linussonEPoly n k).natDegree ≤ (n + 1).choose 2 - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ by
      rw [Finset.mem_Icc] at hk; rw [linussonEPoly_natDegree hk.2]
      have := Nat.choose_le_choose 2 (by omega : 2 ≤ k + 1)
      have hc2 : (2 : ℕ).choose 2 = 1 := by norm_num
      omega
  have hlt : (1 + ∑ k ∈ Finset.Icc 1 n, linussonEPoly n k).natDegree <
      (linussonEPoly n 0).natDegree := by
    have h1 := (Polynomial.natDegree_add_le (1 : Polynomial ℚ) _).trans
      (max_le (by simp) hsum_le)
    omega
  rw [hFeq]
  exact ⟨(Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt).trans hdeg0,
    Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hlt)⟩

/-- Exact degree of `linussonFPoly n` for $n \ge 1$: $\binom{n + 1}{2}$. -/
theorem linussonFPoly_natDegree {n : ℕ} (hn : 1 ≤ n) :
    (linussonFPoly n).natDegree = (n + 1).choose 2 :=
  (linussonFPoly_natDegree_and_leadingCoeff hn).1

/-- Leading coefficient of `linussonFPoly n` for $n \ge 1$ equals that of `linussonEPoly n 0`. -/
theorem linussonFPoly_leadingCoeff {n : ℕ} (hn : 1 ≤ n) :
    (linussonFPoly n).leadingCoeff = (linussonEPoly n 0).leadingCoeff :=
  (linussonFPoly_natDegree_and_leadingCoeff hn).2

/-- Strict positivity of the leading coefficient of `linussonFPoly n` for all $n \in \mathbb{N}$. -/
theorem linussonFPoly_leadingCoeff_pos (n : ℕ) : 0 < (linussonFPoly n).leadingCoeff := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [linussonFPoly_def, Finset.range_one, Finset.sum_singleton, linussonEPoly_self]
    have h2 : (1 + 1 : Polynomial ℚ) = Polynomial.C 2 := by
      rw [← Polynomial.C_1, ← map_add]; norm_num
    rw [h2, Polynomial.leadingCoeff_C]; norm_num
  · rw [linussonFPoly_leadingCoeff hn]; exact linussonEPoly_leadingCoeff_pos (Nat.zero_le n)

/-- The rational polynomial agreeing with the proper count $|S_n^{(p)}|$ for all $p \ge n \ge 1$.
-/
noncomputable def properCardPoly (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.Icc 1 n, linussonEPoly n k

/-- Definitional formula for `properCardPoly`. -/
lemma properCardPoly_def (n : ℕ) :
    properCardPoly n = ∑ k ∈ Finset.Icc 1 n, linussonEPoly n k := by rfl

/-- Evaluation of `properCardPoly n` at every integer $p \ge n \ge 1$ equals $|S_n^{(p)}|$
(`eq:card-Snp`, `thm-asymptotics-p-proper`). -/
theorem properCardPoly_eval {n p : ℕ} (hn : 1 ≤ n) (hnp : n ≤ p) :
    (properCardPoly n).eval (p : ℚ) = ((SProperGen n p).card : ℚ) := by
  rw [properCardPoly_def, eval_finset_sum_poly,
    card_SProperGen_eq_sum_linussonE (by omega : 1 ≤ p), Nat.cast_sum]
  refine Finset.sum_bij (fun k _ ↦ (k : ℤ))
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
    (fun _ _ _ _ h ↦ Nat.cast_injective h)
    (fun j hj ↦ ⟨j.toNat, by rw [Finset.mem_Icc] at hj ⊢; omega,
      Int.toNat_of_nonneg (by rw [Finset.mem_Icc] at hj; omega)⟩)
    (fun k hk ↦ linussonEPoly_eval (Finset.mem_Icc.mp hk).2 hnp)

private lemma properCardPoly_natDegree_and_leadingCoeff {n : ℕ} (hn : 1 ≤ n) :
    (properCardPoly n).natDegree = (n + 1).choose 2 - 1 ∧
    (properCardPoly n).leadingCoeff = (linussonEPoly n 1).leadingCoeff := by
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) :=
    Finset.ext fun k ↦ by simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hPeq : properCardPoly n =
      linussonEPoly n 1 + ∑ k ∈ Finset.Icc 2 n, linussonEPoly n k := by
    rw [properCardPoly_def, hsplit, Finset.sum_insert (by simp)]
  have hdeg1 : (linussonEPoly n 1).natDegree = (n + 1).choose 2 - 1 := by
    rw [linussonEPoly_natDegree hn]; norm_num
  have hlt : ∀ k ∈ Finset.Icc 2 n,
      (linussonEPoly n k).natDegree < (linussonEPoly n 1).natDegree := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk; rw [linussonEPoly_natDegree hk.2, hdeg1]
    have h1 : (2 : ℕ).choose 2 < (k + 1).choose 2 := choose_two_strictMono (by omega) (by omega)
    have h2 : (k + 1).choose 2 ≤ (n + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
    have hc2 : (2 : ℕ).choose 2 = 1 := by norm_num
    omega
  obtain ⟨hd, hlc⟩ := poly_add_sum_natDegree_leadingCoeff (Finset.Icc 2 n) (linussonEPoly n)
    (linussonEPoly n 1) hlt
  rw [← hPeq] at hd hlc
  exact ⟨hd.trans hdeg1, hlc⟩

/-- Exact degree of `properCardPoly n` for $n \ge 1$: $\binom{n + 1}{2} - 1$
(`thm-asymptotics-p-proper`). -/
theorem properCardPoly_natDegree {n : ℕ} (hn : 1 ≤ n) :
    (properCardPoly n).natDegree = (n + 1).choose 2 - 1 :=
  (properCardPoly_natDegree_and_leadingCoeff hn).1

/-- Leading coefficient of `properCardPoly n` for $n \ge 1$ equals that of `linussonEPoly n 1`
(`thm-asymptotics-p-proper`). -/
theorem properCardPoly_leadingCoeff {n : ℕ} (hn : 1 ≤ n) :
    (properCardPoly n).leadingCoeff = (linussonEPoly n 1).leadingCoeff :=
  (properCardPoly_natDegree_and_leadingCoeff hn).2

/-- Strict positivity of the leading coefficient of `properCardPoly n` for $n \ge 1$. -/
theorem properCardPoly_leadingCoeff_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (properCardPoly n).leadingCoeff := by
  rw [properCardPoly_leadingCoeff hn]; exact linussonEPoly_leadingCoeff_pos hn

end Papers.arxiv_2610_14985
