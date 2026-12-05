module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro M. Roch, "Signotopes Induce Unique
   Sink Orientations on Grids", arXiv:2604.04097 (v1), https://arxiv.org/abs/2604.04097v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04097.StraightLineArrangements
public import Papers.arxiv_2604_04097.PolytopeRealizability
import Mathlib.Tactic.FinCases

/-!
# Gale-Dual Simple Polytope Construction for Straight-Line Arrangements

This module constructs, for any simple non-parallel `BlockStraightLineArrangement r b` with
`2 ≤ r` and `2 ≤ b`, a compact simple $H$-polytope `GaleBackwardData.P` in `ℝ^(r + b - 2)`
whose facet nerve matches `GeomHPolytope.prodSimplex ![b - 1, r - 1]` and whose slacks at each
grid vertex `(q, p)` lie on the Gale 2-ray `(q, p)`.

## Main declarations

* `Papers.arxiv_2604_04097.GaleBackwardData`: Gale-dual $H$-polytope data built from `L`.
* `Papers.arxiv_2604_04097.makeGaleBackwardData`, `galeBackward_bounded`,
  `galeBackward_irredundant_and_simple`: verification of compactness, irredundancy, simplicity,
  and exact `geomNerve` isomorphism with $\Delta_{b-1} \times \Delta_{r-1}$.

## Source correspondence

* Section 2, line 144: backward Gale-dual polytope
  construction.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_04097

open Finset
open scoped Matrix

/-- Linear Gale map sending slack vectors on `Δ_{b-1} × Δ_{r-1}` facets to
`∑ s_B (1, m_B) - ∑ s_R (1, m_R) ∈ ℝ²`. -/
@[expose] noncomputable def galeLinMap {r b : ℕ} (L : BlockStraightLineArrangement r b)
    (n : Fin 2 → ℕ) (hn0 : n 0 = b - 1) (hn1 : n 1 = r - 1) :
    ((Σ i : Fin 2, Fin (n i + 1)) → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun s :=
    (∑ q : Fin (n 0 + 1),
      s ⟨0, q⟩ • ![1, L.slope ⟨r + q.1, by have := L.hb; have := q.2; omega⟩]) +
    (∑ p : Fin (n 1 + 1),
      s ⟨1, p⟩ • ![-1, -L.slope ⟨p.1, by have := L.hr; have := p.2; omega⟩])
  map_add' s t := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' a s := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_add, RingHom.id_apply]

private lemma galeLinMap_eval {r b : ℕ} (L : BlockStraightLineArrangement r b)
    (n : Fin 2 → ℕ) (hn0 : n 0 = b - 1) (hn1 : n 1 = r - 1)
    (s : (Σ i : Fin 2, Fin (n i + 1)) → ℝ) :
    galeLinMap L n hn0 hn1 s 0 =
      (∑ q : Fin (n 0 + 1), s ⟨0, q⟩) - ∑ p : Fin (n 1 + 1), s ⟨1, p⟩ ∧
    galeLinMap L n hn0 hn1 s 1 =
      (∑ q : Fin (n 0 + 1), s ⟨0, q⟩ * L.slope ⟨r + q.1, by have := L.hb; have := q.2; omega⟩) -
      (∑ p : Fin (n 1 + 1), s ⟨1, p⟩ * L.slope ⟨p.1, by have := L.hr; have := p.2; omega⟩) := by
  dsimp [galeLinMap]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_neg, Finset.sum_neg_distrib]
  exact ⟨sub_eq_add_neg _ _ |>.symm, sub_eq_add_neg _ _ |>.symm⟩

private lemma galeLinMap_surjective {r b : ℕ} (L : BlockStraightLineArrangement r b)
    (n : Fin 2 → ℕ) (hn0 : n 0 = b - 1) (hn1 : n 1 = r - 1) :
    Function.Surjective (galeLinMap L n hn0 hn1) := by
  intro y
  have hr := L.hr
  have hb := L.hb
  let q0 : Fin (n 0 + 1) := ⟨0, by omega⟩
  let p0 : Fin (n 1 + 1) := ⟨0, by omega⟩
  let mB0 : ℝ := L.slope ⟨r + q0.1, by have := q0.2; omega⟩
  let mR0 : ℝ := L.slope ⟨p0.1, by have := p0.2; omega⟩
  have hm_lt : mR0 < mB0 := L.slope_strictMono (Fin.mk_lt_mk.mpr (by dsimp [p0, q0]; omega))
  have hm_ne : mB0 - mR0 ≠ 0 := (sub_pos.mpr hm_lt).ne'
  let α : ℝ := (y 1 - mR0 * y 0) / (mB0 - mR0)
  let s : (Σ i : Fin 2, Fin (n i + 1)) → ℝ := fun f ↦
    if f = ⟨0, q0⟩ then α
    else if f = ⟨1, p0⟩ then α - y 0
    else 0
  refine ⟨s, funext fun j ↦ ?_⟩
  rcases galeLinMap_eval L n hn0 hn1 s with ⟨h0, h1⟩
  have hsumB : ∑ q : Fin (n 0 + 1), s ⟨0, q⟩ = α := by
    rw [Finset.sum_eq_single q0]
    · simp [s]
    · intro q _ hq; simp [s, hq]
    · intro hm; exact absurd (Finset.mem_univ q0) hm
  have hsumR : ∑ p : Fin (n 1 + 1), s ⟨1, p⟩ = α - y 0 := by
    rw [Finset.sum_eq_single p0]
    · simp [s]
    · intro p _ hp; simp [s, hp]
    · intro hm; exact absurd (Finset.mem_univ p0) hm
  have hsumBm : ∑ q : Fin (n 0 + 1), s ⟨0, q⟩ * L.slope ⟨r + q.1, by have := q.2; omega⟩ =
      α * mB0 := by
    rw [Finset.sum_eq_single q0]
    · simp [s, mB0]
    · intro q _ hq; simp [s, hq]
    · intro hm; exact absurd (Finset.mem_univ q0) hm
  have hsumRm : ∑ p : Fin (n 1 + 1), s ⟨1, p⟩ * L.slope ⟨p.1, by have := p.2; omega⟩ =
      (α - y 0) * mR0 := by
    rw [Finset.sum_eq_single p0]
    · simp [s, mR0]
    · intro p _ hp; simp [s, hp]
    · intro hm; exact absurd (Finset.mem_univ p0) hm
  fin_cases j
  · dsimp; rw [h0, hsumB, hsumR]; ring
  · dsimp; rw [h1, hsumBm, hsumRm]
    have hmul : α * (mB0 - mR0) = y 1 - mR0 * y 0 := div_mul_cancel₀ _ hm_ne
    linarith

private lemma gale_pos_center {r b : ℕ} (L : BlockStraightLineArrangement r b)
    (n : Fin 2 → ℕ) (hn0 : n 0 = b - 1) (hn1 : n 1 = r - 1) :
    ∃ β : (Σ i : Fin 2, Fin (n i + 1)) → ℝ,
      (∀ f, 0 < β f) ∧ galeLinMap L n hn0 hn1 β = ![0, 1] := by
  have hr := L.hr
  have hb := L.hb
  let s₀ : (Σ i : Fin 2, Fin (n i + 1)) → ℝ := fun f ↦
    match f with
    | ⟨0, _⟩ => 1 / (b : ℝ)
    | ⟨1, _⟩ => 1 / (r : ℝ)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hnb : ((n 0 + 1 : ℕ) : ℝ) = b := by exact_mod_cast (by omega : n 0 + 1 = b)
  have hnr : ((n 1 + 1 : ℕ) : ℝ) = r := by exact_mod_cast (by omega : n 1 + 1 = r)
  have h0 : galeLinMap L n hn0 hn1 s₀ 0 = 0 := by
    rw [(galeLinMap_eval L n hn0 hn1 s₀).1]
    simp only [s₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hnb, hnr, mul_one_div_cancel hb_pos.ne', mul_one_div_cancel hr_pos.ne', sub_self]
  have h1_pos : 0 < galeLinMap L n hn0 hn1 s₀ 1 := by
    rw [(galeLinMap_eval L n hn0 hn1 s₀).2, sub_pos]
    let p0 : Fin (n 1 + 1) := ⟨0, by omega⟩
    have hm_mid : ∀ p : Fin (n 1 + 1),
        L.slope ⟨p.1, by have := p.2; omega⟩ < L.slope ⟨r + 0, by omega⟩ := fun p ↦
      L.slope_strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hB_ge : L.slope ⟨r + 0, by omega⟩ ≤
        ∑ q : Fin (n 0 + 1), (1 / (b : ℝ)) * L.slope ⟨r + q.1, by have := q.2; omega⟩ := by
      calc
        L.slope ⟨r + 0, by omega⟩
            = ∑ _q : Fin (n 0 + 1), (1 / (b : ℝ)) * L.slope ⟨r + 0, by omega⟩ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [← mul_assoc, hnb, mul_one_div_cancel hb_pos.ne', one_mul]
        _ ≤ ∑ q : Fin (n 0 + 1), (1 / (b : ℝ)) * L.slope ⟨r + q.1, by have := q.2; omega⟩ := by
            refine Finset.sum_le_sum fun q _ ↦
              mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact L.slope_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
    have hR_lt : ∑ p : Fin (n 1 + 1), (1 / (r : ℝ)) * L.slope ⟨p.1, by have := p.2; omega⟩ <
        L.slope ⟨r + 0, by omega⟩ := by
      calc
        ∑ p : Fin (n 1 + 1), (1 / (r : ℝ)) * L.slope ⟨p.1, by have := p.2; omega⟩
            < ∑ _p : Fin (n 1 + 1), (1 / (r : ℝ)) * L.slope ⟨r + 0, by omega⟩ := by
              refine Finset.sum_lt_sum_of_nonempty ⟨p0, Finset.mem_univ p0⟩ fun p _ ↦
                mul_lt_mul_of_pos_left (hm_mid p) (by positivity)
        _ = L.slope ⟨r + 0, by omega⟩ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← mul_assoc, hnr, mul_one_div_cancel hr_pos.ne', one_mul]
    exact lt_of_lt_of_le hR_lt hB_ge
  let M := galeLinMap L n hn0 hn1 s₀ 1
  refine ⟨fun f ↦ s₀ f / M, fun f ↦ div_pos ?_ h1_pos, funext fun j ↦ ?_⟩
  · rcases f with ⟨i, k⟩
    fin_cases i <;> [dsimp [s₀]; dsimp [s₀]] <;> positivity
  · have hdiv : (fun f ↦ s₀ f / M) = (1 / M) • s₀ := funext fun f ↦ div_eq_inv_mul _ _ |>.trans
      (by simp [smul_eq_mul, one_div])
    rw [hdiv, map_smul]
    fin_cases j
    · simp [h0]
    · simp [M, h1_pos.ne']

/-- Gale-dual $H$-polytope data associated to a straight-line arrangement `L`. -/
structure GaleBackwardData (r b : ℕ) (L : BlockStraightLineArrangement r b)
    (n : Fin 2 → ℕ) where
  /-- Identification `n 0 = b - 1`. -/
  hn0 : n 0 = b - 1
  /-- Identification `n 1 = r - 1`. -/
  hn1 : n 1 = r - 1
  /-- Dimension `r + b - 2` of the Gale-dual $H$-polytope. -/
  d : ℕ
  /-- Equality `d = n 0 + n 1`. -/
  hd : d = n 0 + n 1
  /-- Linear isomorphism from `ℝ^d` onto `ker (galeLinMap L n hn0 hn1)`. -/
  E : (Fin d → ℝ) ≃ₗ[ℝ] LinearMap.ker (galeLinMap L n hn0 hn1)
  /-- Strictly positive affine slack center in `galeLinMap⁻¹(![0, 1])`. -/
  β : (Σ i : Fin 2, Fin (n i + 1)) → ℝ
  /-- Strict positivity of every entry of `β`. -/
  hβ_pos : ∀ f, 0 < β f
  /-- Normalization `galeLinMap L n hn0 hn1 β = ![0, 1]`. -/
  hGβ : galeLinMap L n hn0 hn1 β = ![0, 1]
  /-- The constructed $H$-polytope in `ℝ^d`. -/
  P : GeomHPolytope (Σ i : Fin 2, Fin (n i + 1)) d
  /-- Explicit formula for the facet normals of `P` via `E`. -/
  hP_normal : ∀ f i, P.normal f i = -(E (Pi.single i 1)).1 f
  /-- Explicit bound vector `P.bound = β`. -/
  hP_bound : P.bound = β

/-- Construct `GaleBackwardData r b L n` from any `BlockStraightLineArrangement r b`. -/
noncomputable def makeGaleBackwardData {r b : ℕ} (L : BlockStraightLineArrangement r b)
    (n : Fin 2 → ℕ) (hn0 : n 0 = b - 1) (hn1 : n 1 = r - 1) :
    GaleBackwardData r b L n := by
  classical
  let G := galeLinMap L n hn0 hn1
  have hG_range : LinearMap.range G = ⊤ :=
    LinearMap.range_eq_top.mpr (galeLinMap_surjective L n hn0 hn1)
  let d := n 0 + n 1
  have hrank : Module.finrank ℝ (LinearMap.ker G) = d := by
    have h1 := LinearMap.finrank_range_add_finrank_ker G
    rw [hG_range, finrank_top, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
      Fintype.card_sigma, Fin.sum_univ_two, Fintype.card_fin, Fintype.card_fin] at h1
    omega
  let B := Module.finBasisOfFinrankEq ℝ (LinearMap.ker G) hrank
  let E : (Fin d → ℝ) ≃ₗ[ℝ] LinearMap.ker G :=
    (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin d)).symm.trans B.repr.symm
  let β := (gale_pos_center L n hn0 hn1).choose
  have hβ_spec := (gale_pos_center L n hn0 hn1).choose_spec
  let P : GeomHPolytope (Σ i : Fin 2, Fin (n i + 1)) d :=
    { normal := fun f i ↦ -(E (Pi.single i 1)).1 f
      bound := β }
  exact
    { hn0 := hn0, hn1 := hn1, d := d, hd := rfl, E := E,
      β := β, hβ_pos := hβ_spec.1, hGβ := hβ_spec.2,
      P := P, hP_normal := fun _ _ ↦ rfl, hP_bound := rfl }

/-- Slack identity `P.bound f - P.normal f ⬝ᵥ x = β f + (E x).1 f`. -/
lemma galeBackward_slack_formula {r b : ℕ} {L : BlockStraightLineArrangement r b}
    {n : Fin 2 → ℕ} (D : GaleBackwardData r b L n) (x : Fin D.d → ℝ)
    (f : Σ i : Fin 2, Fin (n i + 1)) :
    D.P.bound f - D.P.normal f ⬝ᵥ x = D.β f + (D.E x).1 f := by
  have hx : x = ∑ i : Fin D.d, x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hEx : (D.E x).1 = ∑ i : Fin D.d, x i • (D.E (Pi.single i 1)).1 := by
    conv_lhs => rw [hx, map_sum]
    simp [map_smul]
  have hdot : D.P.normal f ⬝ᵥ x = -((D.E x).1 f) := by
    rw [hEx, Finset.sum_apply, dotProduct]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [D.hP_normal]
    ring
  rw [D.hP_bound, hdot]; ring

/-- Nonnegative vectors `s` with `galeLinMap s = ![0, 1]` correspond uniquely to points
of `D.P.carrier`. -/
lemma galeBackward_carrier_iff {r b : ℕ} {L : BlockStraightLineArrangement r b}
    {n : Fin 2 → ℕ} (D : GaleBackwardData r b L n) {s : (Σ i : Fin 2, Fin (n i + 1)) → ℝ}
    (hs0 : ∀ f, 0 ≤ s f) (hsG : galeLinMap L n D.hn0 D.hn1 s = ![0, 1]) :
    ∃! x : Fin D.d → ℝ, x ∈ D.P.carrier ∧ ∀ f, D.P.bound f - D.P.normal f ⬝ᵥ x = s f := by
  have hker : s - D.β ∈ LinearMap.ker (galeLinMap L n D.hn0 D.hn1) := by
    rw [LinearMap.mem_ker, map_sub, hsG, D.hGβ, sub_self]
  let x := D.E.symm ⟨s - D.β, hker⟩
  have hx_eq : ∀ f, D.P.bound f - D.P.normal f ⬝ᵥ x = s f := fun f ↦ by
    rw [galeBackward_slack_formula D x f]
    have hE : (D.E x).1 = s - D.β := congrArg Subtype.val (D.E.apply_symm_apply ⟨s - D.β, hker⟩)
    rw [hE, Pi.sub_apply]; ring
  refine ⟨x, ⟨GeomHPolytope.mem_carrier_iff.mpr fun f ↦ by linarith [hs0 f, hx_eq f], hx_eq⟩,
    fun y ⟨_, hy⟩ ↦ ?_⟩
  have hEy : D.E y = D.E x := Subtype.ext <| funext fun f ↦ by
    have h1 := hy f; have h2 := hx_eq f
    rw [galeBackward_slack_formula D y f] at h1
    rw [galeBackward_slack_formula D x f] at h2
    linarith
  exact D.E.injective hEy

/-- Nonnegative pair-slack witness placing `(q, p)` on the unique vertex ray in
`ker(galeLinMap)`. -/
lemma galeBackward_pair_slack {r b : ℕ} {L : BlockStraightLineArrangement r b}
    {n : Fin 2 → ℕ} (D : GaleBackwardData r b L n)
    (q : Fin (n 0 + 1)) (p : Fin (n 1 + 1)) :
    let mR : Fin (n 1 + 1) → ℝ :=
      fun p' ↦ L.slope ⟨p'.1, by have := L.hr; have := p'.2; have := D.hn1; omega⟩
    let mB : Fin (n 0 + 1) → ℝ :=
      fun q' ↦ L.slope ⟨r + q'.1, by have := L.hb; have := q'.2; have := D.hn0; omega⟩
    let s : (Σ i : Fin 2, Fin (n i + 1)) → ℝ := fun f ↦
      if f = ⟨0, q⟩ then 1 / (mB q - mR p)
      else if f = ⟨1, p⟩ then 1 / (mB q - mR p)
      else 0
    (∀ f, 0 ≤ s f) ∧ galeLinMap L n D.hn0 D.hn1 s = ![0, 1] := by
  intro mR mB s
  have hm_pos : 0 < mB q - mR p := sub_pos.mpr <| L.slope_strictMono <|
    Fin.mk_lt_mk.mpr (by have := L.hr; have := D.hn1; have := p.2; omega)
  refine ⟨fun f ↦ by dsimp [s]; split_ifs <;> positivity, funext fun j ↦ ?_⟩
  rcases galeLinMap_eval L n D.hn0 D.hn1 s with ⟨h0, h1⟩
  have hsumB : ∑ q' : Fin (n 0 + 1), s ⟨0, q'⟩ = 1 / (mB q - mR p) := by
    rw [Finset.sum_eq_single q]
    · simp [s]
    · intro q' _ hne; simp [s, hne]
    · intro hm; exact absurd (Finset.mem_univ q) hm
  have hsumR : ∑ p' : Fin (n 1 + 1), s ⟨1, p'⟩ = 1 / (mB q - mR p) := by
    rw [Finset.sum_eq_single p]
    · simp [s]
    · intro p' _ hne; simp [s, hne]
    · intro hm; exact absurd (Finset.mem_univ p) hm
  have hsumBm :
      ∑ q' : Fin (n 0 + 1),
        s ⟨0, q'⟩ * L.slope ⟨r + q'.1, by have := L.hb; have := q'.2; have := D.hn0; omega⟩ =
        mB q / (mB q - mR p) := by
    rw [Finset.sum_eq_single q]
    · simp only [s, ↓reduceIte, mB, one_div, inv_mul_eq_div]
    · intro q' _ hne; simp [s, hne]
    · intro hm; exact absurd (Finset.mem_univ q) hm
  have hsumRm :
      ∑ p' : Fin (n 1 + 1),
        s ⟨1, p'⟩ * L.slope ⟨p'.1, by have := L.hr; have := p'.2; have := D.hn1; omega⟩ =
        mR p / (mB q - mR p) := by
    rw [Finset.sum_eq_single p]
    · simp only [s, ↓reduceIte, show (⟨1, p⟩ : Σ i : Fin 2, Fin (n i + 1)) ≠ ⟨0, q⟩ by simp,
        mR, one_div, inv_mul_eq_div]
    · intro p' _ hne; simp [s, hne]
    · intro hm; exact absurd (Finset.mem_univ p) hm
  fin_cases j
  · dsimp; rw [h0, hsumB, hsumR, sub_self]
  · dsimp; rw [h1, hsumBm, hsumRm, ← sub_div, div_self hm_pos.ne']

/-- Boundedness of the Gale-dual $H$-polytope `D.P.carrier`. -/
lemma galeBackward_bounded {r b : ℕ} {L : BlockStraightLineArrangement r b}
    {n : Fin 2 → ℕ} (D : GaleBackwardData r b L n) :
    Bornology.IsBounded D.P.carrier := by
  classical
  have hr := L.hr
  have hb := L.hb
  have hn0 := D.hn0
  have hn1 := D.hn1
  let pmax : Fin (n 1 + 1) := ⟨n 1, Nat.lt_succ_self _⟩
  let q0 : Fin (n 0 + 1) := ⟨0, by omega⟩
  let mRmax : ℝ := L.slope ⟨pmax.1, by have := pmax.2; omega⟩
  let mBmin : ℝ := L.slope ⟨r + q0.1, by have := q0.2; omega⟩
  have hm_gap : 0 < mBmin - mRmax := sub_pos.mpr <| L.slope_strictMono <|
    Fin.mk_lt_mk.mpr (by dsimp [pmax, q0]; omega)
  have hs_le : ∀ x ∈ D.P.carrier, ∀ f : Σ i : Fin 2, Fin (n i + 1),
      D.P.bound f - D.P.normal f ⬝ᵥ x ≤ 1 / (mBmin - mRmax) := fun x hx ↦ by
    let s := fun f ↦ D.P.bound f - D.P.normal f ⬝ᵥ x
    have hs0 : ∀ f, 0 ≤ s f := fun f ↦ sub_nonneg.mpr (GeomHPolytope.mem_carrier_iff.mp hx f)
    have hsG : galeLinMap L n D.hn0 D.hn1 s = ![0, 1] := by
      have hsub : s - D.β = (D.E x).1 := funext fun f ↦ by
        simp only [Pi.sub_apply, s, galeBackward_slack_formula D x f]; ring
      have hker : galeLinMap L n D.hn0 D.hn1 (s - D.β) = 0 :=
        hsub ▸ LinearMap.mem_ker.mp (D.E x).2
      rw [map_sub, sub_eq_zero] at hker
      exact hker.trans D.hGβ
    have hev := galeLinMap_eval L n D.hn0 D.hn1 s
    rw [hsG] at hev
    have h0 : ∑ q : Fin (n 0 + 1), s ⟨0, q⟩ = ∑ p : Fin (n 1 + 1), s ⟨1, p⟩ :=
      sub_eq_zero.mp (by simpa using hev.1.symm)
    have h1 :
        (∑ q : Fin (n 0 + 1), s ⟨0, q⟩ * L.slope ⟨r + q.1, by have := q.2; omega⟩) -
        (∑ p : Fin (n 1 + 1), s ⟨1, p⟩ * L.slope ⟨p.1, by have := p.2; omega⟩) = 1 := by
      simpa using hev.2.symm
    have hB_ge :
        (∑ q : Fin (n 0 + 1), s ⟨0, q⟩) * mBmin ≤
          ∑ q : Fin (n 0 + 1), s ⟨0, q⟩ * L.slope ⟨r + q.1, by have := q.2; omega⟩ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left ?_ (hs0 ⟨0, q⟩)
      exact L.slope_strictMono.monotone (Fin.mk_le_mk.mpr (by dsimp [q0]; omega))
    have hR_le :
        ∑ p : Fin (n 1 + 1), s ⟨1, p⟩ * L.slope ⟨p.1, by have := p.2; omega⟩ ≤
          (∑ p : Fin (n 1 + 1), s ⟨1, p⟩) * mRmax := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ (hs0 ⟨1, p⟩)
      exact L.slope_strictMono.monotone (Fin.mk_le_mk.mpr (by dsimp [pmax]; omega))
    have htot_le : ∑ q : Fin (n 0 + 1), s ⟨0, q⟩ ≤ 1 / (mBmin - mRmax) := by
      have hmul : (∑ q : Fin (n 0 + 1), s ⟨0, q⟩) * (mBmin - mRmax) ≤ 1 := by
        calc
          (∑ q : Fin (n 0 + 1), s ⟨0, q⟩) * (mBmin - mRmax)
              = (∑ q : Fin (n 0 + 1), s ⟨0, q⟩) * mBmin -
                  (∑ p : Fin (n 1 + 1), s ⟨1, p⟩) * mRmax := by rw [h0]; ring
          _ ≤ (∑ q : Fin (n 0 + 1), s ⟨0, q⟩ * L.slope ⟨r + q.1, by have := q.2; omega⟩) -
                (∑ p : Fin (n 1 + 1), s ⟨1, p⟩ * L.slope ⟨p.1, by have := p.2; omega⟩) :=
              sub_le_sub hB_ge hR_le
          _ = 1 := h1
      exact (le_div_iff₀ hm_gap).mpr hmul
    intro f
    rcases f with ⟨i, k⟩
    fin_cases i
    · exact (Finset.single_le_sum (fun q _ ↦ hs0 ⟨0, q⟩) (Finset.mem_univ k)).trans htot_le
    · exact (Finset.single_le_sum (fun p _ ↦ hs0 ⟨1, p⟩) (Finset.mem_univ k)).trans (h0 ▸ htot_le)
  let proj : LinearMap.ker (galeLinMap L n D.hn0 D.hn1) →ₗ[ℝ]
      ((Σ i : Fin 2, Fin (n i + 1)) → ℝ) := (LinearMap.ker (galeLinMap L n D.hn0 D.hn1)).subtype
  let incl : (Fin D.d → ℝ) →ₗ[ℝ] ((Σ i : Fin 2, Fin (n i + 1)) → ℝ) :=
    proj.comp D.E.toLinearMap
  have hincl_inj : Function.Injective incl :=
    Subtype.val_injective.comp D.E.injective
  let e_range : (Fin D.d → ℝ) ≃ₗ[ℝ] LinearMap.range incl :=
    LinearEquiv.ofInjective incl hincl_inj
  let ce_inv : ContinuousLinearMap (RingHom.id ℝ) (LinearMap.range incl) (Fin D.d → ℝ) :=
    e_range.symm.toLinearMap.toContinuousLinearMap
  obtain ⟨C, _, hC_op⟩ := ce_inv.bound
  have hC : ∀ x : Fin D.d → ℝ, ‖x‖ ≤ C * ‖incl x‖ := fun x ↦ by
    have h1 := hC_op ⟨incl x, LinearMap.mem_range_self incl x⟩
    have hx_eq : e_range.symm ⟨incl x, LinearMap.mem_range_self incl x⟩ = x :=
      e_range.left_inv x
    simpa [ce_inv, hx_eq] using h1
  let B := ∑ f : Σ i : Fin 2, Fin (n i + 1), (D.β f + 1 / (mBmin - mRmax))
  refine isBounded_iff_forall_norm_le.mpr ⟨|C| * B, fun x hx ↦ ?_⟩
  have hincl_le : ‖incl x‖ ≤ B := by
    refine pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun f _ ↦ by
      have := D.hβ_pos f; positivity) |>.mpr fun f ↦ ?_
    have hslack_ge : 0 ≤ D.β f + (D.E x).1 f := by
      rw [← galeBackward_slack_formula D x f]
      exact sub_nonneg.mpr (GeomHPolytope.mem_carrier_iff.mp hx f)
    have hslack_le : D.β f + (D.E x).1 f ≤ 1 / (mBmin - mRmax) := by
      rw [← galeBackward_slack_formula D x f]; exact hs_le x hx f
    have habs : |(D.E x).1 f| ≤ D.β f + 1 / (mBmin - mRmax) := abs_le.mpr
      ⟨by linarith [D.hβ_pos f], by linarith [D.hβ_pos f]⟩
    have hsingle : D.β f + 1 / (mBmin - mRmax) ≤ B :=
      Finset.single_le_sum (f := fun g : Σ i : Fin 2, Fin (n i + 1) ↦ D.β g + 1 / (mBmin - mRmax))
        (fun g _ ↦ by have := D.hβ_pos g; positivity) (Finset.mem_univ f)
    exact (show ‖(incl x) f‖ = |(D.E x).1 f| from rfl).trans_le (habs.trans hsingle)
  calc
    ‖x‖ ≤ C * ‖incl x‖ := hC x
    _ ≤ |C| * ‖incl x‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
    _ ≤ |C| * B := mul_le_mul_of_nonneg_left hincl_le (abs_nonneg C)

private lemma galeBackward_mem_nerve_iff {r b : ℕ} {L : BlockStraightLineArrangement r b}
    {n : Fin 2 → ℕ} (D : GaleBackwardData r b L n)
    (σ : Finset (Σ i : Fin 2, Fin (n i + 1))) :
    (D.P.faceSet σ).Nonempty ↔ σ ∈ (GeomHPolytope.prodSimplex n).geomNerve := by
  have hr := L.hr
  have hb := L.hb
  have hn0 := D.hn0
  have hn1 := D.hn1
  rw [GeomHPolytope.mem_geomNerve_prodSimplex_iff]
  refine ⟨fun ⟨x, hx⟩ i hall ↦ ?_, fun hnot ↦ ?_⟩
  · have hx_f := GeomHPolytope.mem_faceSet_iff.mp hx
    let s : (Σ i : Fin 2, Fin (n i + 1)) → ℝ := fun f ↦ D.P.bound f - D.P.normal f ⬝ᵥ x
    have hs0 : ∀ f, 0 ≤ s f := fun f ↦ sub_nonneg.mpr (GeomHPolytope.mem_carrier_iff.mp hx_f.1 f)
    have hs_zero : ∀ f ∈ σ, s f = 0 := fun f hf ↦ sub_eq_zero.mpr (hx_f.2 f hf).symm
    have hsG : galeLinMap L n D.hn0 D.hn1 s = ![0, 1] := by
      have hsub : s - D.β = (D.E x).1 := funext fun f ↦ by
        simp only [Pi.sub_apply, s, galeBackward_slack_formula D x f]; ring
      have hker : galeLinMap L n D.hn0 D.hn1 (s - D.β) = 0 :=
        hsub ▸ LinearMap.mem_ker.mp (D.E x).2
      rw [map_sub, sub_eq_zero] at hker
      exact hker.trans D.hGβ
    have hev := galeLinMap_eval L n D.hn0 D.hn1 s
    rw [hsG] at hev
    have hev0 : 0 = ∑ q : Fin (n 0 + 1), s ⟨0, q⟩ - ∑ p : Fin (n 1 + 1), s ⟨1, p⟩ := by
      simpa using hev.1
    have hev1 : 1 =
        (∑ q : Fin (n 0 + 1), s ⟨0, q⟩ * L.slope ⟨r + q.1, by have := q.2; omega⟩) -
        (∑ p : Fin (n 1 + 1), s ⟨1, p⟩ * L.slope ⟨p.1, by have := p.2; omega⟩) := by
      simpa using hev.2
    fin_cases i
    · have hB0 : ∑ q : Fin (n 0 + 1), s ⟨0, q⟩ = 0 :=
        Finset.sum_eq_zero fun q _ ↦ hs_zero ⟨0, q⟩ (hall q)
      have hR0 : ∑ p : Fin (n 1 + 1), s ⟨1, p⟩ = 0 := by linarith
      have hsR0 : ∀ p : Fin (n 1 + 1), s ⟨1, p⟩ = 0 := fun p ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun p' _ ↦ hs0 ⟨1, p'⟩)).mp hR0 p
          (Finset.mem_univ p)
      have h10 : (∑ q : Fin (n 0 + 1),
            s ⟨0, q⟩ * L.slope ⟨r + q.1, by have := q.2; omega⟩) -
          (∑ p : Fin (n 1 + 1),
            s ⟨1, p⟩ * L.slope ⟨p.1, by have := p.2; omega⟩) = 0 := by
        simp [fun q ↦ hs_zero ⟨0, q⟩ (hall q), hsR0]
      linarith
    · have hR0 : ∑ p : Fin (n 1 + 1), s ⟨1, p⟩ = 0 :=
        Finset.sum_eq_zero fun p _ ↦ hs_zero ⟨1, p⟩ (hall p)
      have hB0 : ∑ q : Fin (n 0 + 1), s ⟨0, q⟩ = 0 := by linarith
      have hsB0 : ∀ q : Fin (n 0 + 1), s ⟨0, q⟩ = 0 := fun q ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun q' _ ↦ hs0 ⟨0, q'⟩)).mp hB0 q
          (Finset.mem_univ q)
      have h10 : (∑ q : Fin (n 0 + 1),
            s ⟨0, q⟩ * L.slope ⟨r + q.1, by have := q.2; omega⟩) -
          (∑ p : Fin (n 1 + 1),
            s ⟨1, p⟩ * L.slope ⟨p.1, by have := p.2; omega⟩) = 0 := by
        simp [hsB0, fun p ↦ hs_zero ⟨1, p⟩ (hall p)]
      linarith
  · have hex0 : ∃ q : Fin (n 0 + 1), ⟨0, q⟩ ∉ σ := not_forall.mp (hnot 0)
    have hex1 : ∃ p : Fin (n 1 + 1), ⟨1, p⟩ ∉ σ := not_forall.mp (hnot 1)
    obtain ⟨q, hq⟩ := hex0; obtain ⟨p, hp⟩ := hex1
    obtain ⟨hs0, hsG⟩ := galeBackward_pair_slack D q p
    obtain ⟨x, ⟨hxP, hxg⟩, _⟩ := galeBackward_carrier_iff D hs0 hsG
    refine ⟨x, GeomHPolytope.mem_faceSet_iff.mpr ⟨hxP, fun f hf ↦ ?_⟩⟩
    have hne0 : f ≠ ⟨0, q⟩ := fun hEq ↦ hq (hEq ▸ hf)
    have hne1 : f ≠ ⟨1, p⟩ := fun hEq ↦ hp (hEq ▸ hf)
    have hsl := hxg f
    dsimp only at hsl
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne1)] at hsl
    linarith

/-- Irredundancy, geometric simplicity, and `geomNerve` isomorphism with `prodSimplex n`. -/
lemma galeBackward_irredundant_and_simple {r b : ℕ} {L : BlockStraightLineArrangement r b}
    {n : Fin 2 → ℕ} (hr2 : 2 ≤ r) (hb2 : 2 ≤ b) (D : GaleBackwardData r b L n) :
    (∀ f, ∃ x ∈ D.P.carrier, D.P.activeFacets x = {f}) ∧
    (∀ σ, (D.P.faceSet σ).Nonempty → LinearIndependent ℝ (fun f : σ ↦ D.P.normal f.1)) ∧
    (∀ σ, σ ∈ D.P.geomNerve ↔ σ ∈ (GeomHPolytope.prodSimplex n).geomNerve) := by
  classical
  have hr := L.hr
  have hb := L.hb
  have hn0 := D.hn0
  have hn1 := D.hn1
  have hirred : ∀ f, ∃ x ∈ D.P.carrier, D.P.activeFacets x = {f} := by
    intro f
    let S : Finset (Σ i : Fin 2, Fin (n i + 1)) := Finset.univ.erase f
    have hS_0 : ∃ q : Fin (n 0 + 1), (⟨0, q⟩ : Σ i : Fin 2, Fin (n i + 1)) ∈ S := by
      rcases f with ⟨i, k⟩
      fin_cases i
      · refine ⟨⟨if k.1 = 0 then 1 else 0, by rw [hn0]; split_ifs <;> omega⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩⟩
        have hk := congrArg (fun z : Σ i : Fin 2, Fin (n i + 1) ↦ z.2.1) h
        dsimp at hk; split_ifs at hk <;> omega
      · exact ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩⟩
    have hS_1 : ∃ p : Fin (n 1 + 1), (⟨1, p⟩ : Σ i : Fin 2, Fin (n i + 1)) ∈ S := by
      rcases f with ⟨i, k⟩
      fin_cases i
      · exact ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩⟩
      · refine ⟨⟨if k.1 = 0 then 1 else 0, by rw [hn1]; split_ifs <;> omega⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩⟩
        have hk := congrArg (fun z : Σ i : Fin 2, Fin (n i + 1) ↦ z.2.1) h
        dsimp at hk; split_ifs at hk <;> omega
    let wB (q : Fin (n 0 + 1)) : ℝ := if (⟨0, q⟩ : Σ i : Fin 2, Fin (n i + 1)) = f then 0 else 1
    let wR (p : Fin (n 1 + 1)) : ℝ := if (⟨1, p⟩ : Σ i : Fin 2, Fin (n i + 1)) = f then 0 else 1
    let sB : ℝ := ∑ q : Fin (n 0 + 1), wB q
    let sR : ℝ := ∑ p : Fin (n 1 + 1), wR p
    have hsB_pos : 0 < sB := by
      obtain ⟨q, hq⟩ := hS_0
      have hqf : (⟨0, q⟩ : Σ i : Fin 2, Fin (n i + 1)) ≠ f := (Finset.mem_erase.mp hq).1
      exact Finset.sum_pos' (fun q' _ ↦ by dsimp [wB]; split_ifs <;> norm_num)
        ⟨q, Finset.mem_univ q, by simp [wB, hqf]⟩
    have hsR_pos : 0 < sR := by
      obtain ⟨p, hp⟩ := hS_1
      have hpf : (⟨1, p⟩ : Σ i : Fin 2, Fin (n i + 1)) ≠ f := (Finset.mem_erase.mp hp).1
      exact Finset.sum_pos' (fun p' _ ↦ by dsimp [wR]; split_ifs <;> norm_num)
        ⟨p, Finset.mem_univ p, by simp [wR, hpf]⟩
    let t₀ : (Σ i : Fin 2, Fin (n i + 1)) → ℝ := fun g ↦
      match g with
      | ⟨0, q⟩ => wB q / sB
      | ⟨1, p⟩ => wR p / sR
    have hsum1 : (∑ q : Fin (n 0 + 1), t₀ ⟨0, q⟩) = 1 := by
      calc
        ∑ q : Fin (n 0 + 1), t₀ ⟨0, q⟩ = (∑ q : Fin (n 0 + 1), wB q) / sB := by
          simp only [t₀, ← Finset.sum_div]
        _ = 1 := div_self hsB_pos.ne'
    have hsum2 : (∑ p : Fin (n 1 + 1), t₀ ⟨1, p⟩) = 1 := by
      calc
        ∑ p : Fin (n 1 + 1), t₀ ⟨1, p⟩ = (∑ p : Fin (n 1 + 1), wR p) / sR := by
          simp only [t₀, ← Finset.sum_div]
        _ = 1 := div_self hsR_pos.ne'
    have ht₀_eval0 : galeLinMap L n hn0 hn1 t₀ 0 = 0 := by
      rw [(galeLinMap_eval L n hn0 hn1 t₀).1, hsum1, hsum2, sub_self]
    have ht₀_eval1 : 0 < galeLinMap L n hn0 hn1 t₀ 1 := by
      rw [(galeLinMap_eval L n hn0 hn1 t₀).2, sub_pos]
      have hm_mid : ∀ p : Fin (n 1 + 1),
          L.slope ⟨p.1, by have := p.2; omega⟩ < L.slope ⟨r + 0, by omega⟩ := fun p ↦
        L.slope_strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hB_ge : L.slope ⟨r + 0, by omega⟩ ≤
          ∑ q : Fin (n 0 + 1), t₀ ⟨0, q⟩ * L.slope ⟨r + q.1, by have := q.2; omega⟩ := by
        calc
          L.slope ⟨r + 0, by omega⟩
              = ∑ q : Fin (n 0 + 1), t₀ ⟨0, q⟩ * L.slope ⟨r + 0, by omega⟩ := by
                rw [← Finset.sum_mul, hsum1, one_mul]
          _ ≤ ∑ q : Fin (n 0 + 1), t₀ ⟨0, q⟩ * L.slope ⟨r + q.1, by have := q.2; omega⟩ := by
              refine Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left ?_ ?_
              · exact L.slope_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
              · dsimp [t₀, wB]; split_ifs <;> positivity
      have hR_lt : ∑ p : Fin (n 1 + 1), t₀ ⟨1, p⟩ * L.slope ⟨p.1, by have := p.2; omega⟩ <
          L.slope ⟨r + 0, by omega⟩ := by
        obtain ⟨p_witness, hp_mem⟩ := hS_1
        have hp_ne : (⟨1, p_witness⟩ : Σ i : Fin 2, Fin (n i + 1)) ≠ f :=
          (Finset.mem_erase.mp hp_mem).1
        have hp_pos : 0 < t₀ ⟨1, p_witness⟩ := by
          dsimp [t₀, wR]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp_ne)]
          exact div_pos one_pos hsR_pos
        calc
          ∑ p : Fin (n 1 + 1), t₀ ⟨1, p⟩ * L.slope ⟨p.1, by have := p.2; omega⟩
              < ∑ p : Fin (n 1 + 1), t₀ ⟨1, p⟩ * L.slope ⟨r + 0, by omega⟩ := by
                refine Finset.sum_lt_sum (fun p _ ↦ mul_le_mul_of_nonneg_left (hm_mid p).le ?_)
                  ⟨p_witness, Finset.mem_univ p_witness,
                    mul_lt_mul_of_pos_left (hm_mid p_witness) hp_pos⟩
                dsimp [t₀, wR]; split_ifs <;> positivity
          _ = L.slope ⟨r + 0, by omega⟩ := by rw [← Finset.sum_mul, hsum2, one_mul]
      exact lt_of_lt_of_le hR_lt hB_ge
    let M := galeLinMap L n hn0 hn1 t₀ 1
    let s : (Σ i : Fin 2, Fin (n i + 1)) → ℝ := fun g ↦ t₀ g / M
    have hs0 : ∀ g, 0 ≤ s g := fun g ↦ div_nonneg (by
      rcases g with ⟨i, k⟩
      fin_cases i
      · dsimp [t₀, wB]; split_ifs <;> positivity
      · dsimp [t₀, wR]; split_ifs <;> positivity) ht₀_eval1.le
    have hsG : galeLinMap L n hn0 hn1 s = ![0, 1] := by
      have hdiv : s = (1 / M) • t₀ := funext fun g ↦ div_eq_inv_mul _ _ |>.trans
        (by simp [smul_eq_mul, one_div])
      rw [hdiv, map_smul]
      ext j; fin_cases j
      · simp [ht₀_eval0]
      · simp [M, ht₀_eval1.ne']
    obtain ⟨x, ⟨hxP, hxg⟩, _⟩ := galeBackward_carrier_iff D hs0 hsG
    refine ⟨x, hxP, Finset.ext fun g ↦ ?_⟩
    rw [GeomHPolytope.mem_activeFacets_iff, Finset.mem_singleton]
    have hsl := hxg g
    have hpos_iff : 0 < s g ↔ g ≠ f := by
      rcases g with ⟨i, k⟩
      fin_cases i
      · by_cases hgf : (⟨0, k⟩ : Σ i : Fin 2, Fin (n i + 1)) = f
        · have ht : t₀ ⟨0, k⟩ = 0 := by
            change wB k / sB = 0; dsimp [wB]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hgf h),
              zero_div]
          have hs_eq : s ⟨0, k⟩ = 0 := by change t₀ ⟨0, k⟩ / M = 0; rw [ht, zero_div]
          refine ⟨fun h ↦ absurd (hs_eq ▸ h) (lt_irrefl 0), fun hne ↦ absurd hgf hne⟩
        · refine ⟨fun _ ↦ hgf, fun _ ↦ ?_⟩
          have ht : t₀ ⟨0, k⟩ = 1 / sB := by
            change wB k / sB = 1 / sB; dsimp [wB]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgf)]
          change 0 < t₀ ⟨0, k⟩ / M
          rw [ht]
          exact div_pos (div_pos one_pos hsB_pos) ht₀_eval1
      · by_cases hgf : (⟨1, k⟩ : Σ i : Fin 2, Fin (n i + 1)) = f
        · have ht : t₀ ⟨1, k⟩ = 0 := by
            change wR k / sR = 0; dsimp [wR]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hgf h),
              zero_div]
          have hs_eq : s ⟨1, k⟩ = 0 := by change t₀ ⟨1, k⟩ / M = 0; rw [ht, zero_div]
          refine ⟨fun h ↦ absurd (hs_eq ▸ h) (lt_irrefl 0), fun hne ↦ absurd hgf hne⟩
        · refine ⟨fun _ ↦ hgf, fun _ ↦ ?_⟩
          have ht : t₀ ⟨1, k⟩ = 1 / sR := by
            change wR k / sR = 1 / sR; dsimp [wR]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgf)]
          change 0 < t₀ ⟨1, k⟩ / M
          rw [ht]
          exact div_pos (div_pos one_pos hsR_pos) ht₀_eval1
    constructor
    · intro heq
      by_contra hne
      have hp : 0 < s g := hpos_iff.mpr hne
      linarith
    · intro heq; subst heq
      have hz : s g = 0 := by
        by_contra hnz
        have hlt := (hpos_iff).mp (lt_of_le_of_ne (hs0 g) (Ne.symm hnz))
        exact hlt rfl
      linarith
  have hsimple : ∀ σ, (D.P.faceSet σ).Nonempty →
      LinearIndependent ℝ (fun f : σ ↦ D.P.normal f.1) := by
    intro σ hσ
    have hσn : ∀ i : Fin 2, ¬∀ k : Fin (n i + 1), ⟨i, k⟩ ∈ σ :=
      (GeomHPolytope.mem_geomNerve_prodSimplex_iff n σ).mp ((galeBackward_mem_nerve_iff D σ).mp hσ)
    obtain ⟨q₀, hq₀⟩ := not_forall.mp (hσn 0)
    obtain ⟨p₀, hp₀⟩ := not_forall.mp (hσn 1)
    rw [Fintype.linearIndependent_iff]
    intro a ha g
    let y : (Σ i : Fin 2, Fin (n i + 1)) → ℝ := fun f ↦
      if hf : f ∈ σ then a ⟨f, hf⟩ else 0
    have hy_sum : ∑ f : Σ i : Fin 2, Fin (n i + 1), y f • D.P.normal f = 0 := by
      have h1 : ∑ f ∈ σ.attach, a f • D.P.normal f.1 = 0 := ha
      have heq1 : ∑ f ∈ σ.attach, y f.1 • D.P.normal f.1 =
          ∑ f ∈ σ.attach, a f • D.P.normal f.1 :=
        Finset.sum_congr rfl fun f _ ↦ by simp [y, f.2]
      have hsub : ∑ f ∈ σ, y f • D.P.normal f =
          ∑ f : Σ i : Fin 2, Fin (n i + 1), y f • D.P.normal f :=
        Finset.sum_subset (Finset.subset_univ σ) fun f _ hnf ↦ by simp [y, hnf]
      rw [← hsub, ← Finset.sum_attach (s := σ) (f := fun f ↦ y f • D.P.normal f), heq1, h1]
    have hy_ortho : ∀ x : Fin D.d → ℝ,
        ∑ f : Σ i : Fin 2, Fin (n i + 1), y f * (D.E x).1 f = 0 := fun x ↦ by
      have hdot := congrArg (· ⬝ᵥ x) hy_sum
      rw [sum_dotProduct, zero_dotProduct] at hdot
      have hterm : ∀ f : Σ i : Fin 2, Fin (n i + 1),
          (y f • D.P.normal f) ⬝ᵥ x = -(y f * (D.E x).1 f) := fun f ↦ by
        have hdot_f : D.P.normal f ⬝ᵥ x = -((D.E x).1 f) := by
          have := galeBackward_slack_formula D x f
          rw [D.hP_bound] at this; linarith
        rw [smul_dotProduct, hdot_f, smul_eq_mul, mul_neg]
      simp_rw [hterm, Finset.sum_neg_distrib, neg_eq_zero] at hdot
      exact hdot
    let Lf : ((Σ i : Fin 2, Fin (n i + 1)) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ ∑ f, y f * v f
        map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c u ↦ by simp [mul_left_comm, Finset.mul_sum] }
    let G := galeLinMap L n D.hn0 D.hn1
    have hker_le : LinearMap.ker G ≤ LinearMap.ker Lf := fun v hv ↦ by
      obtain ⟨x, hx⟩ := D.E.surjective ⟨v, hv⟩
      have hEq : (D.E x).1 = v := congrArg Subtype.val hx
      rw [LinearMap.mem_ker]; dsimp [Lf]; rw [← hEq]; exact hy_ortho x
    have hdual_factor : ∃ μ : Fin 2 → ℝ, ∀ v, Lf v = μ ⬝ᵥ G v := by
      let v₀ : Fin 2 → ((Σ i : Fin 2, Fin (n i + 1)) → ℝ) := fun j ↦
        ((galeLinMap_surjective L n D.hn0 D.hn1) (Pi.single j 1)).choose
      have hv₀ : ∀ j : Fin 2, G (v₀ j) = Pi.single j 1 := fun j ↦
        ((galeLinMap_surjective L n D.hn0 D.hn1) (Pi.single j 1)).choose_spec
      refine ⟨fun j ↦ Lf (v₀ j), fun v ↦ ?_⟩
      have hker_diff : v - ∑ j : Fin 2, (G v j) • v₀ j ∈ LinearMap.ker G := by
        rw [LinearMap.mem_ker, map_sub, map_sum]
        simp_rw [map_smul, hv₀]
        have hsum_single : ∑ j : Fin 2, G v j • Pi.single j (1 : ℝ) = G v := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        rw [hsum_single, sub_self]
      have hLf_zero := LinearMap.mem_ker.mp (hker_le hker_diff)
      rw [map_sub, map_sum, sub_eq_zero] at hLf_zero
      simp_rw [map_smul, smul_eq_mul] at hLf_zero
      rw [hLf_zero, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    obtain ⟨μ, hμ⟩ := hdual_factor
    have hy_form0 : ∀ q : Fin (n 0 + 1),
        y ⟨0, q⟩ = μ 0 + μ 1 * L.slope ⟨r + q.1, by have := q.2; omega⟩ := fun q ↦ by
      have h1 := hμ (Pi.single (⟨0, q⟩ : Σ i : Fin 2, Fin (n i + 1)) 1)
      have hL : Lf (Pi.single ⟨0, q⟩ 1) = y ⟨0, q⟩ := by
        dsimp [Lf]
        rw [Finset.sum_eq_single (⟨0, q⟩ : Σ i : Fin 2, Fin (n i + 1))]
        · simp
        · intro f' _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hG : G (Pi.single (⟨0, q⟩ : Σ i : Fin 2, Fin (n i + 1)) 1) =
          ![1, L.slope ⟨r + q.1, by have := q.2; omega⟩] := by
        ext j; fin_cases j <;> simp [G, galeLinMap, Pi.single_apply]
      rw [hL, hG] at h1
      simpa [dotProduct, Fin.sum_univ_two] using h1
    have hy_form1 : ∀ p : Fin (n 1 + 1),
        y ⟨1, p⟩ = -(μ 0 + μ 1 * L.slope ⟨p.1, by have := p.2; omega⟩) := fun p ↦ by
      have h1 := hμ (Pi.single (⟨1, p⟩ : Σ i : Fin 2, Fin (n i + 1)) 1)
      have hL : Lf (Pi.single ⟨1, p⟩ 1) = y ⟨1, p⟩ := by
        dsimp [Lf]
        rw [Finset.sum_eq_single (⟨1, p⟩ : Σ i : Fin 2, Fin (n i + 1))]
        · simp
        · intro f' _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hG : G (Pi.single (⟨1, p⟩ : Σ i : Fin 2, Fin (n i + 1)) 1) =
          ![-1, -L.slope ⟨p.1, by have := p.2; omega⟩] := by
        ext j; fin_cases j <;> simp [G, galeLinMap, Pi.single_apply]
      rw [hL, hG, dotProduct, Fin.sum_univ_two] at h1
      dsimp at h1
      linarith
    have hy0 : y ⟨0, q₀⟩ = 0 := by simp [y, hq₀]
    have hy1 : y ⟨1, p₀⟩ = 0 := by simp [y, hp₀]
    rw [hy_form0 q₀] at hy0
    rw [hy_form1 p₀] at hy1
    have hm_ne : L.slope ⟨r + q₀.1, by have := q₀.2; omega⟩ -
        L.slope ⟨p₀.1, by have := p₀.2; omega⟩ ≠ 0 :=
      (sub_pos.mpr <| L.slope_strictMono <| Fin.mk_lt_mk.mpr (by omega)).ne'
    have hμ1 : μ 1 = 0 := by
      have hmul : μ 1 * (L.slope ⟨r + q₀.1, by have := q₀.2; omega⟩ -
          L.slope ⟨p₀.1, by have := p₀.2; omega⟩) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right hm_ne
    have hμ0 : μ 0 = 0 := by
      have hy0' : μ 0 + 0 * L.slope ⟨r + q₀.1, by have := q₀.2; omega⟩ = 0 := hμ1 ▸ hy0
      linarith
    have hyg : y g.1 = 0 := by
      rcases g.1 with ⟨i, k⟩
      fin_cases i
      · change y ⟨0, k⟩ = 0; rw [hy_form0 k, hμ0, hμ1, zero_mul, add_zero]
      · change y ⟨1, k⟩ = 0; rw [hy_form1 k, hμ0, hμ1, zero_mul, add_zero, neg_zero]
    simpa [y, g.2] using hyg
  refine ⟨hirred, hsimple, fun σ ↦ ?_⟩
  rw [GeomHPolytope.mem_geomNerve_iff, galeBackward_mem_nerve_iff]

end Papers.arxiv_2604_04097
