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

public import Papers.arxiv_2602_11975.RectMatMulLaser

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional Graph Tensors and Conic Decompositions (Section 6.2)

This module formalizes Section 6.2 (`sec:frac_graphs`) and the `t`-triangle exponent identity
from Section 6.3:
- `FinMultigraph.isIso_of_mult_eq`: loopless multigraphs on the same vertex set with equal
  unordered-pair edge multiplicities are isomorphic.
- `FracGraph V`: fractional graphs with nonnegative rational weights on loopless unordered pairs,
  least common denominator `lcmDen`, scaled multigraph realization `toMultigraph`, and fractional
  graph exponent `fracGraphExponent F G`.
- `rem_omega_frac_def`: denominator independence `ω(G) = ω(d • G) / d`.
- `lem_frac_power_mult`: `ω(α • G) = α · ω(G)` for positive rationals `α`.
- `eq_frac_subadd` and `lem_cone`: subadditivity under rational conic combinations and
  `ω(G) = min_{ℋ ∈ C(G)} ω(ℋ)`.
- `tTriangle` (`Δ_{d, t}(i, j, k)`) and `fracGraphExponent_tTriangle`:
  `ω(Δ_{d, t}(i, j, k)) = ω(t)`.
-/

public section

namespace Papers.arxiv_2602_11975

open Finset

/-! ### Multigraph Isomorphism from Edge Multiplicities -/

/-- Two finite loopless multigraphs on the same vertex set `V` with identical unordered-pair
edge multiplicities are isomorphic. -/
theorem FinMultigraph.isIso_of_mult_eq {V E₁ E₂ : Type*} [DecidableEq V]
    [Fintype E₁] [Fintype E₂] (G₁ : FinMultigraph V E₁) (G₂ : FinMultigraph V E₂)
    (hmult : ∀ e : Sym2 V,
      (Finset.univ.filter fun i : E₁ => s(G₁.u i, G₁.v i) = e).card =
      (Finset.univ.filter fun j : E₂ => s(G₂.u j, G₂.v j) = e).card) :
    G₁.IsIso G₂ := by
  classical
  have hfib : ∀ e : Sym2 V,
      Nonempty ({i : E₁ // s(G₁.u i, G₁.v i) = e} ≃ {j : E₂ // s(G₂.u j, G₂.v j) = e}) := by
    intro e
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact hmult e
  let φ : ∀ e : Sym2 V,
      {i : E₁ // s(G₁.u i, G₁.v i) = e} ≃ {j : E₂ // s(G₂.u j, G₂.v j) = e} :=
    fun e => Classical.choice (hfib e)
  have hsymm_cast : ∀ (e₁ e₂ : Sym2 V) (he : e₁ = e₂)
      (x : {j : E₂ // s(G₂.u j, G₂.v j) = e₁}),
      ((φ e₁).symm x).1 = ((φ e₂).symm ⟨x.1, x.2.trans he⟩).1 := by
    rintro _ _ rfl _; rfl
  have hfwd_cast : ∀ (e₁ e₂ : Sym2 V) (he : e₁ = e₂)
      (x : {i : E₁ // s(G₁.u i, G₁.v i) = e₁}),
      (φ e₁ x).1 = (φ e₂ ⟨x.1, x.2.trans he⟩).1 := by
    rintro _ _ rfl _; rfl
  refine ⟨Equiv.refl V,
    { toFun := fun i => (φ s(G₁.u i, G₁.v i) ⟨i, rfl⟩).1
      invFun := fun j => ((φ s(G₂.u j, G₂.v j)).symm ⟨j, rfl⟩).1
      left_inv := fun i => by
        let e := s(G₁.u i, G₁.v i)
        let y := φ e ⟨i, rfl⟩
        have hy : s(G₂.u y.1, G₂.v y.1) = e := y.2
        change ((φ s(G₂.u y.1, G₂.v y.1)).symm ⟨y.1, rfl⟩).1 = i
        rw [hsymm_cast _ e hy ⟨y.1, rfl⟩]
        have heq : (⟨y.1, rfl.trans hy⟩ : {j : E₂ // s(G₂.u j, G₂.v j) = e}) = y := Subtype.ext rfl
        rw [heq, Equiv.symm_apply_apply]
      right_inv := fun j => by
        let e := s(G₂.u j, G₂.v j)
        let x := (φ e).symm ⟨j, rfl⟩
        have hx : s(G₁.u x.1, G₁.v x.1) = e := x.2
        change (φ s(G₁.u x.1, G₁.v x.1) ⟨x.1, rfl⟩).1 = j
        rw [hfwd_cast _ e hx ⟨x.1, rfl⟩]
        have heq : (⟨x.1, rfl.trans hx⟩ : {i : E₁ // s(G₁.u i, G₁.v i) = e}) = x := Subtype.ext rfl
        rw [heq, Equiv.apply_symm_apply] },
    fun i => (φ s(G₁.u i, G₁.v i) ⟨i, rfl⟩).2.symm⟩

/-! ### Fractional Graphs (`FracGraph`) and Denominator Scaling -/

/-- A fractional graph on vertex set `V` assigns a nonnegative rational weight `weight e` to each
unordered pair `e : Sym2 V`, with zero weight on loops `s(v, v)`. -/
@[ext] structure FracGraph (V : Type*) where
  /-- Rational edge weight on each unordered pair of vertices. -/
  weight : Sym2 V → ℚ
  /-- All edge weights are nonnegative. -/
  nonneg : ∀ e, 0 ≤ weight e
  /-- Diagonal (loop) pairs have zero weight. -/
  loopless : ∀ v : V, weight s(v, v) = 0

instance {V : Type*} : Zero (FracGraph V) where
  zero := ⟨fun _ => 0, fun _ => le_rfl, fun _ => rfl⟩

instance {V : Type*} : Add (FracGraph V) where
  add G H :=
    ⟨fun e => G.weight e + H.weight e,
     fun e => add_nonneg (G.nonneg e) (H.nonneg e),
     fun v => by rw [G.loopless v, H.loopless v, add_zero]⟩

instance {V : Type*} : AddCommMonoid (FracGraph V) where
  zero_add G := by ext e; exact zero_add _
  add_zero G := by ext e; exact add_zero _
  add_assoc G H K := by ext e; exact add_assoc _ _ _
  add_comm G H := by ext e; exact add_comm _ _
  nsmul := nsmulRec

@[simp] theorem FracGraph.weight_zero {V : Type*} (e : Sym2 V) :
    (0 : FracGraph V).weight e = 0 := rfl

@[simp] theorem FracGraph.weight_add {V : Type*} (G H : FracGraph V) (e : Sym2 V) :
    (G + H).weight e = G.weight e + H.weight e := rfl

theorem FracGraph.weight_list_sum {V : Type*} (L : List (FracGraph V)) (e : Sym2 V) :
    L.sum.weight e = (L.map fun H => H.weight e).sum := by
  induction L with
  | nil => simp
  | cons H T ih => simp [ih]

/-- Scaling a fractional graph by a nonnegative rational `α`. -/
@[expose] def FracGraph.smul {V : Type*} (α : ℚ) (hα : 0 ≤ α) (G : FracGraph V) : FracGraph V where
  weight e := α * G.weight e
  nonneg e := mul_nonneg hα (G.nonneg e)
  loopless v := by rw [G.loopless v, mul_zero]

@[simp] theorem FracGraph.weight_smul {V : Type*} (α : ℚ) (hα : 0 ≤ α) (G : FracGraph V)
    (e : Sym2 V) : (G.smul α hα).weight e = α * G.weight e := rfl

/-- Embed an ordinary finite loopless multigraph as a fractional graph with integer weights equal
to its edge multiplicities. -/
@[expose, simps weight] def FinMultigraph.toFracGraph {V E : Type*} [DecidableEq V] [Fintype E]
    (G : FinMultigraph V E) : FracGraph V where
  weight e := ((Finset.univ.filter fun i : E => s(G.u i, G.v i) = e).card : ℚ)
  nonneg _ := Nat.cast_nonneg _
  loopless v := by
    have hempty : (Finset.univ.filter fun i : E => s(G.u i, G.v i) = s(v, v)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ h
      rcases Sym2.eq_iff.mp h with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact G.loopless i (hu.trans hv.symm)
      · exact G.loopless i (hu.trans hv.symm)
    rw [hempty, Finset.card_empty, Nat.cast_zero]

theorem FinMultigraph.toFracGraph_add {V E₁ E₂ : Type*} [DecidableEq V] [Fintype E₁] [Fintype E₂]
    (G₁ : FinMultigraph V E₁) (G₂ : FinMultigraph V E₂) :
    (G₁.add G₂).toFracGraph = G₁.toFracGraph + G₂.toFracGraph := by
  ext e
  change ((Finset.univ.filter fun i : E₁ ⊕ E₂ =>
        s((G₁.add G₂).u i, (G₁.add G₂).v i) = e).card : ℚ) =
      ((Finset.univ.filter fun i : E₁ => s(G₁.u i, G₁.v i) = e).card : ℚ) +
      ((Finset.univ.filter fun j : E₂ => s(G₂.u j, G₂.v j) = e).card : ℚ)
  have hcard : (Finset.univ.filter fun i : E₁ ⊕ E₂ =>
        s((G₁.add G₂).u i, (G₁.add G₂).v i) = e).card =
      (Finset.univ.filter fun i : E₁ => s(G₁.u i, G₁.v i) = e).card +
      (Finset.univ.filter fun j : E₂ => s(G₂.u j, G₂.v j) = e).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
      ← Fintype.card_sum]
    refine Fintype.card_congr
      { toFun := fun ⟨i, hi⟩ => match i with
          | .inl a => .inl ⟨a, hi⟩
          | .inr b => .inr ⟨b, hi⟩
        invFun := fun s => match s with
          | .inl ⟨a, hi⟩ => ⟨.inl a, hi⟩
          | .inr ⟨b, hi⟩ => ⟨.inr b, hi⟩
        left_inv := fun ⟨i, _⟩ => by cases i <;> rfl
        right_inv := fun s => by cases s <;> rfl }
  rw [hcard, Nat.cast_add]

/-- Integer multiplicity `(d / q.den) * q.num.natAbs` representing `d * q` when `q ≥ 0` and
`q.den ∣ d`. -/
@[expose] def scaledNat (d : ℕ) (q : ℚ) : ℕ := (d / q.den) * q.num.natAbs

private theorem rat_num_natAbs_cast_eq {q : ℚ} (hq : 0 ≤ q) :
    ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
  have hnn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnn]

private theorem rat_mul_den_eq_num (q : ℚ) : q * (q.den : ℚ) = (q.num : ℚ) := by
  have hden0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  conv_lhs => arg 1; rw [← Rat.num_div_den q]
  exact div_mul_cancel₀ _ hden0

private theorem rat_den_dvd_of_mul_eq_nat {d m : ℕ} {q : ℚ} (hq : (d : ℚ) * q = (m : ℚ)) :
    q.den ∣ d := by
  have h1 : (m : ℚ) * (q.den : ℚ) = (d : ℚ) * (q.num : ℚ) := by
    rw [← hq, mul_assoc, rat_mul_den_eq_num q]
  have h2 : ((m * q.den : ℕ) : ℤ) = (d : ℤ) * q.num := by
    have hq2 : (((m * q.den : ℕ) : ℤ) : ℚ) = (((d : ℤ) * q.num : ℤ) : ℚ) := by
      push_cast; exact h1
    exact Int.cast_injective hq2
  have hdvd_z : (q.den : ℤ) ∣ (d : ℤ) * q.num := ⟨(m : ℤ), by push_cast at h2; linarith⟩
  have hdvd_n : q.den ∣ d * q.num.natAbs := by
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdvd_z
  exact q.reduced.symm.dvd_of_dvd_mul_right hdvd_n

private theorem cast_scaledNat {d : ℕ} {q : ℚ} (hq : 0 ≤ q) (hd : q.den ∣ d) :
    (scaledNat d q : ℚ) = (d : ℚ) * q := by
  have hden0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hdiv : ((d / q.den : ℕ) : ℚ) * (q.den : ℚ) = (d : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  apply mul_right_cancel₀ hden0
  dsimp only [scaledNat]
  rw [Nat.cast_mul, rat_num_natAbs_cast_eq hq, mul_assoc (d : ℚ), rat_mul_den_eq_num q]
  calc ((d / q.den : ℕ) : ℚ) * (q.num : ℚ) * (q.den : ℚ)
      = ((d / q.den : ℕ) : ℚ) * (q.den : ℚ) * (q.num : ℚ) := by ring
    _ = (d : ℚ) * (q.num : ℚ) := by rw [hdiv]

private theorem scaledNat_mul_left {k d : ℕ} {q : ℚ} (hq : 0 ≤ q) (hd : q.den ∣ d) :
    scaledNat (k * d) q = k * scaledNat d q := by
  have hkd : q.den ∣ k * d := dvd_mul_of_dvd_right hd k
  have hq' : ((scaledNat (k * d) q : ℕ) : ℚ) = ((k * scaledNat d q : ℕ) : ℚ) := by
    rw [cast_scaledNat hq hkd, Nat.cast_mul, Nat.cast_mul, cast_scaledNat hq hd, mul_assoc]
  exact_mod_cast hq'

private theorem scaledNat_add {d : ℕ} {q₁ q₂ : ℚ} (h₁ : 0 ≤ q₁) (h₂ : 0 ≤ q₂)
    (hd₁ : q₁.den ∣ d) (hd₂ : q₂.den ∣ d) :
    scaledNat d (q₁ + q₂) = scaledNat d q₁ + scaledNat d q₂ := by
  have hmul : (d : ℚ) * (q₁ + q₂) = ((scaledNat d q₁ + scaledNat d q₂ : ℕ) : ℚ) := by
    rw [mul_add, ← cast_scaledNat h₁ hd₁, ← cast_scaledNat h₂ hd₂, Nat.cast_add]
  have hden : (q₁ + q₂).den ∣ d := rat_den_dvd_of_mul_eq_nat hmul
  have hq' : ((scaledNat d (q₁ + q₂) : ℕ) : ℚ) = ((scaledNat d q₁ + scaledNat d q₂ : ℕ) : ℚ) := by
    rw [cast_scaledNat (add_nonneg h₁ h₂) hden, hmul]
  exact_mod_cast hq'

/-- Least common denominator `d_G` of a fractional graph `G` on a finite vertex set `V`. -/
@[expose] def FracGraph.lcmDen {V : Type*} [Fintype V] (G : FracGraph V) : ℕ :=
  Finset.univ.lcm fun e : Sym2 V => (G.weight e).den

theorem FracGraph.dvd_lcmDen {V : Type*} [Fintype V] (G : FracGraph V)
    (e : Sym2 V) : (G.weight e).den ∣ G.lcmDen :=
  Finset.dvd_lcm (Finset.mem_univ e)

theorem FracGraph.lcmDen_pos {V : Type*} [Fintype V] (G : FracGraph V) :
    0 < G.lcmDen := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have h := Finset.lcm_eq_zero_iff.mp h0
  rcases h with ⟨e, _, he⟩
  exact (G.weight e).den_nz he

/-- Realization of `d • G` as a finite loopless multigraph on `V` when every edge weight has
denominator dividing `d`. -/
noncomputable def FracGraph.toMultigraph {V : Type*}
    (G : FracGraph V) (d : ℕ) :
    FinMultigraph V (Σ e : {e : Sym2 V // ¬ e.IsDiag}, Fin (scaledNat d (G.weight e.1))) where
  u x := x.1.1.out.1
  v x := x.1.1.out.2
  loopless x := fun heq => by
    apply x.1.2
    have hmk : s(x.1.1.out.1, x.1.1.out.2) = x.1.1 := Quot.out_eq x.1.1
    rw [← hmk, heq]
    exact Sym2.mk_isDiag_iff.mpr rfl

private theorem FracGraph.mult_toMultigraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : FracGraph V) (d : ℕ) (e : Sym2 V) :
    (Finset.univ.filter fun x :
        (Σ p : {p : Sym2 V // ¬ p.IsDiag}, Fin (scaledNat d (G.weight p.1))) =>
        s((G.toMultigraph d).u x, (G.toMultigraph d).v x) = e).card =
      scaledNat d (G.weight e) := by
  classical
  have hout : ∀ x : Σ p : {p : Sym2 V // ¬ p.IsDiag}, Fin (scaledNat d (G.weight p.1)),
      s((G.toMultigraph d).u x, (G.toMultigraph d).v x) = x.1.1 := fun x => Quot.out_eq x.1.1
  simp_rw [hout]
  induction e using Sym2.ind with
  | _ a b =>
    by_cases hdiag : s(a, b).IsDiag
    · have hab : a = b := Sym2.mk_isDiag_iff.mp hdiag
      subst hab
      have h0 : G.weight s(a, a) = 0 := G.loopless a
      have hs0 : scaledNat d (G.weight s(a, a)) = 0 := by simp [scaledNat, h0]
      rw [hs0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      exact x.1.2 (hx ▸ hdiag)
    · rw [← Fintype.card_subtype]
      have hcard : Fintype.card
          {x : Σ p : {p : Sym2 V // ¬ p.IsDiag}, Fin (scaledNat d (G.weight p.1)) //
            x.1.1 = s(a, b)} =
          Fintype.card (Fin (scaledNat d (G.weight s(a, b)))) := by
        refine Fintype.card_congr
          { toFun := fun ⟨⟨⟨p, _⟩, k⟩, hpe⟩ =>
              have hpe' : p = s(a, b) := hpe
              hpe' ▸ k
            invFun := fun k => ⟨⟨⟨s(a, b), hdiag⟩, k⟩, rfl⟩
            left_inv := fun ⟨⟨⟨p, _⟩, k⟩, hpe⟩ => by
              dsimp only at hpe; subst hpe; rfl
            right_inv := fun _ => rfl }
      simpa [Fintype.card_fin] using hcard

/-- The graph exponent `ω(G) = ω(d_G · G) / d_G` of a fractional graph `G` (Section 6.2). -/
@[expose] noncomputable def fracGraphExponent (F : Type*) [CommSemiring F] {V : Type*}
    [Fintype V] [DecidableEq V] (G : FracGraph V) : ℝ :=
  graphExponent F (G.toMultigraph G.lcmDen) / (G.lcmDen : ℝ)

theorem fracGraphExponent_nonneg (F : Type*) [CommSemiring F] {V : Type*}
    [Fintype V] [DecidableEq V] (G : FracGraph V) : 0 ≤ fracGraphExponent F G :=
  div_nonneg (graphExponent_nonneg F _) (Nat.cast_nonneg _)

private theorem card_filter_smul_multigraph {V E : Type*} [DecidableEq V] [Fintype E]
    (G : FinMultigraph V E) (k : ℕ) (e : Sym2 V) :
    (Finset.univ.filter fun p : Fin k × E => s((G.smul k).u p, (G.smul k).v p) = e).card =
      k * (Finset.univ.filter fun x : E => s(G.u x, G.v x) = e).card := by
  classical
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  have h := Fintype.card_congr
    ({ toFun := fun ⟨⟨t, x⟩, hx⟩ => (t, ⟨x, hx⟩)
       invFun := fun ⟨t, ⟨x, hx⟩⟩ => ⟨(t, x), hx⟩
       left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
       right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl } :
      {p : Fin k × E // s((G.smul k).u p, (G.smul k).v p) = e} ≃
        Fin k × {x : E // s(G.u x, G.v x) = e})
  simpa [Fintype.card_prod, Fintype.card_fin] using h

/-- Remark 6.1 (`rem:omega-frac-def`, `main.tex:1567-1573`): for any positive integer `d ≥ 1`
such that `d • G` has integer edge weights (i.e., `(G.weight e).den ∣ d` for all `e`),
`ω(G) = ω(d • G) / d`. -/
theorem rem_omega_frac_def (F : Type*) [CommSemiring F] {V : Type*}
    [Fintype V] [DecidableEq V] (G : FracGraph V) {d : ℕ} (hd1 : 1 ≤ d)
    (hdvd : ∀ e : Sym2 V, (G.weight e).den ∣ d) :
    fracGraphExponent F G = graphExponent F (G.toMultigraph d) / (d : ℝ) := by
  have hd_lcm : G.lcmDen ∣ d := Finset.lcm_dvd fun e _ => hdvd e
  rcases hd_lcm with ⟨k, hk⟩
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0; simp at hk; omega
  have hiso : (G.toMultigraph d).IsIso ((G.toMultigraph G.lcmDen).smul k) := by
    refine FinMultigraph.isIso_of_mult_eq _ _ fun e => ?_
    rw [FracGraph.mult_toMultigraph, card_filter_smul_multigraph, FracGraph.mult_toMultigraph,
      hk, mul_comm G.lcmDen k]
    exact scaledNat_mul_left (G.nonneg e) (G.dvd_lcmDen e)
  rw [graphExponent_iso F hiso, lem_power_mult F _ hk1, hk, Nat.cast_mul]
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hl_ne : (G.lcmDen : ℝ) ≠ 0 := by exact_mod_cast G.lcmDen_pos.ne'
  dsimp only [fracGraphExponent]
  field_simp [hk_ne, hl_ne]

/-- For an ordinary multigraph `G`, the fractional exponent `ω(G.toFracGraph)` agrees with
`graphExponent F G`. -/
theorem fracGraphExponent_toFracGraph (F : Type*) [CommSemiring F] {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] (G : FinMultigraph V E) :
    fracGraphExponent F G.toFracGraph = graphExponent F G := by
  have hdvd : ∀ e : Sym2 V, (G.toFracGraph.weight e).den ∣ 1 := fun e => by
    simp [FinMultigraph.toFracGraph]
  rw [rem_omega_frac_def F G.toFracGraph le_rfl hdvd, Nat.cast_one, div_one]
  refine graphExponent_iso F (FinMultigraph.isIso_of_mult_eq _ _ fun e => ?_)
  rw [FracGraph.mult_toMultigraph]
  simp [FinMultigraph.toFracGraph, scaledNat]

/-- Lemma 6.2 (`lem:frac-power-mult`, `main.tex:1578-1591`): for every fractional graph `G` and
every positive rational `α > 0`, `ω(α • G) = α · ω(G)`. -/
theorem lem_frac_power_mult (F : Type*) [CommSemiring F] {V : Type*}
    [Fintype V] [DecidableEq V] (G : FracGraph V) {α : ℚ} (hα : 0 < α) :
    fracGraphExponent F (G.smul α hα.le) = (α : ℝ) * fracGraphExponent F G := by
  let d : ℕ := α.den * G.lcmDen
  have hd1 : 1 ≤ d := Nat.mul_pos (Nat.pos_of_ne_zero α.den_nz) G.lcmDen_pos
  have ha_pos : 0 < α.num.natAbs := by
    have hnum : 0 < α.num := Rat.num_pos.mpr hα
    omega
  have hα_eq : (α.den : ℚ) * α = (α.num.natAbs : ℚ) := by
    rw [rat_num_natAbs_cast_eq hα.le, mul_comm, rat_mul_den_eq_num α]
  have hprod_eq : ∀ e : Sym2 V, (d : ℚ) * ((G.smul α hα.le).weight e) =
      ((α.num.natAbs * scaledNat G.lcmDen (G.weight e) : ℕ) : ℚ) := fun e => by
    dsimp only [d, FracGraph.smul]
    rw [Nat.cast_mul, Nat.cast_mul, cast_scaledNat (G.nonneg e) (G.dvd_lcmDen e)]
    calc (α.den : ℚ) * (G.lcmDen : ℚ) * (α * G.weight e)
        = ((α.den : ℚ) * α) * ((G.lcmDen : ℚ) * G.weight e) := by ring
      _ = (α.num.natAbs : ℚ) * ((G.lcmDen : ℚ) * G.weight e) := by rw [hα_eq]
  have hdvd : ∀ e : Sym2 V, ((G.smul α hα.le).weight e).den ∣ d := fun e =>
    rat_den_dvd_of_mul_eq_nat (hprod_eq e)
  have hiso : ((G.smul α hα.le).toMultigraph d).IsIso
      ((G.toMultigraph G.lcmDen).smul α.num.natAbs) := by
    refine FinMultigraph.isIso_of_mult_eq _ _ fun e => ?_
    rw [FracGraph.mult_toMultigraph, card_filter_smul_multigraph, FracGraph.mult_toMultigraph]
    have hq_eq : ((scaledNat d ((G.smul α hα.le).weight e) : ℕ) : ℚ) =
        ((α.num.natAbs * scaledNat G.lcmDen (G.weight e) : ℕ) : ℚ) := by
      rw [cast_scaledNat ((G.smul α hα.le).nonneg e) (hdvd e), hprod_eq e]
    exact_mod_cast hq_eq
  rw [rem_omega_frac_def F (G.smul α hα.le) hd1 hdvd, graphExponent_iso F hiso,
    lem_power_mult F _ ha_pos]
  dsimp only [fracGraphExponent, d]
  rw [Nat.cast_mul]
  have hnum_r : ((α.num.natAbs : ℕ) : ℝ) = (α.num : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hα.le)]
  have hα_r : (α : ℝ) = (α.num : ℝ) / (α.den : ℝ) := Rat.cast_def α
  have hden0 : (α.den : ℝ) ≠ 0 := by exact_mod_cast α.den_nz
  have hl0 : (G.lcmDen : ℝ) ≠ 0 := by exact_mod_cast G.lcmDen_pos.ne'
  rw [hnum_r, hα_r]
  field_simp [hden0, hl0]

/-- Subadditivity of fractional graph exponents: `ω(G + H) ≤ ω(G) + ω(H)`. -/
theorem fracGraphExponent_add_le (F : Type*) [CommSemiring F] {V : Type*}
    [Fintype V] [DecidableEq V] (G H : FracGraph V) :
    fracGraphExponent F (G + H) ≤ fracGraphExponent F G + fracGraphExponent F H := by
  let d : ℕ := G.lcmDen * H.lcmDen
  have hd1 : 1 ≤ d := Nat.mul_pos G.lcmDen_pos H.lcmDen_pos
  have hdG : ∀ e : Sym2 V, (G.weight e).den ∣ d := fun e =>
    dvd_mul_of_dvd_left (G.dvd_lcmDen e) H.lcmDen
  have hdH : ∀ e : Sym2 V, (H.weight e).den ∣ d := fun e =>
    dvd_mul_of_dvd_right (H.dvd_lcmDen e) G.lcmDen
  have hdGH : ∀ e : Sym2 V, ((G + H).weight e).den ∣ d := fun e => by
    refine rat_den_dvd_of_mul_eq_nat (m := scaledNat d (G.weight e) + scaledNat d (H.weight e)) ?_
    rw [FracGraph.weight_add, mul_add, ← cast_scaledNat (G.nonneg e) (hdG e),
      ← cast_scaledNat (H.nonneg e) (hdH e), Nat.cast_add]
  have hiso : ((G + H).toMultigraph d).IsIso ((G.toMultigraph d).add (H.toMultigraph d)) := by
    refine FinMultigraph.isIso_of_mult_eq _ _ fun e => ?_
    rw [FracGraph.mult_toMultigraph]
    have hadd : (Finset.univ.filter fun x : _ ⊕ _ =>
          s(((G.toMultigraph d).add (H.toMultigraph d)).u x,
            ((G.toMultigraph d).add (H.toMultigraph d)).v x) = e).card =
        (Finset.univ.filter fun x =>
          s((G.toMultigraph d).u x, (G.toMultigraph d).v x) = e).card +
        (Finset.univ.filter fun y =>
          s((H.toMultigraph d).u y, (H.toMultigraph d).v y) = e).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
        ← Fintype.card_sum]
      refine Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ => match x with
            | .inl a => .inl ⟨a, hx⟩
            | .inr b => .inr ⟨b, hx⟩
          invFun := fun s => match s with
            | .inl ⟨a, hx⟩ => ⟨.inl a, hx⟩
            | .inr ⟨b, hx⟩ => ⟨.inr b, hx⟩
          left_inv := fun ⟨x, _⟩ => by cases x <;> rfl
          right_inv := fun s => by cases s <;> rfl }
    rw [hadd, FracGraph.mult_toMultigraph, FracGraph.mult_toMultigraph]
    exact scaledNat_add (G.nonneg e) (H.nonneg e) (hdG e) (hdH e)
  rw [rem_omega_frac_def F (G + H) hd1 hdGH, rem_omega_frac_def F G hd1 hdG,
    rem_omega_frac_def F H hd1 hdH, graphExponent_iso F hiso, ← add_div]
  exact div_le_div_of_nonneg_right (graphExponent_add_le F _ _) (Nat.cast_nonneg d)

theorem fracGraphExponent_zero (F : Type*) [CommSemiring F] {V : Type*}
    [Fintype V] [DecidableEq V] :
    fracGraphExponent F (0 : FracGraph V) = 0 := by
  apply le_antisymm _ (fracGraphExponent_nonneg F 0)
  have hdvd : ∀ e : Sym2 V, ((0 : FracGraph V).weight e).den ∣ 1 := fun e => by simp
  rw [rem_omega_frac_def F 0 le_rfl hdvd, Nat.cast_one, div_one]
  have hle := graphExponent_le_card_edges F ((0 : FracGraph V).toMultigraph 1)
  have hcard : Fintype.card (Σ e : {e : Sym2 V // ¬ e.IsDiag},
      Fin (scaledNat 1 ((0 : FracGraph V).weight e.1))) = 0 := by
    simp [scaledNat]
  rw [hcard, Nat.cast_zero] at hle
  exact hle

/-- Equation (15) (`eq:frac-subadd`, `main.tex:1594-1597`): subadditivity under finite rational
conic combinations `ω(∑_i α_i • G_i) ≤ ∑_i α_i · ω(G_i)`. -/
theorem eq_frac_subadd (F : Type*) [CommSemiring F] {V ι : Type*}
    [Fintype V] [DecidableEq V] (s : Finset ι)
    (α : ι → ℚ) (hα : ∀ i, 0 < α i) (G : ι → FracGraph V) :
    fracGraphExponent F (∑ i ∈ s, (G i).smul (α i) (hα i).le) ≤
      ∑ i ∈ s, (α i : ℝ) * fracGraphExponent F (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fracGraphExponent_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := fracGraphExponent_add_le F ((G a).smul (α a) (hα a).le)
      (∑ i ∈ t, (G i).smul (α i) (hα i).le)
    rw [lem_frac_power_mult F (G a) (hα a)] at h1
    exact h1.trans (add_le_add le_rfl ih)

/-- List-sum form of subadditivity for conic decompositions `ℋ : List (FracGraph V)`. -/
theorem fracGraphExponent_list_sum_le (F : Type*) [CommSemiring F] {V : Type*}
    [Fintype V] [DecidableEq V] (ℋ : List (FracGraph V)) :
    fracGraphExponent F ℋ.sum ≤ (ℋ.map (fracGraphExponent F)).sum := by
  induction ℋ with
  | nil => simp [fracGraphExponent_zero]
  | cons H T ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (fracGraphExponent_add_le F H T.sum).trans (add_le_add le_rfl ih)

/-- Conic decomposition exponent `ω(ℋ) = ∑_{H ∈ ℋ} ω(H)`. -/
@[expose] noncomputable def conicDecompExp (F : Type*) [CommSemiring F] {V : Type*}
    [Fintype V] [DecidableEq V] (ℋ : List (FracGraph V)) : ℝ :=
  (ℋ.map (fracGraphExponent F)).sum

@[simp] theorem conicDecompExp_nil (F : Type*) [CommSemiring F] {V : Type*}
    [Fintype V] [DecidableEq V] : conicDecompExp F ([] : List (FracGraph V)) = 0 := rfl

@[simp] theorem conicDecompExp_cons (F : Type*) [CommSemiring F] {V : Type*}
    [Fintype V] [DecidableEq V] (H : FracGraph V) (T : List (FracGraph V)) :
    conicDecompExp F (H :: T) = fracGraphExponent F H + conicDecompExp F T := rfl

/-- Lemma 6.3 (`lem:cone`, `main.tex:1609-1617`): for every fractional graph `G`,
`ω(G) = min_{ℋ ∈ C(G)} ω(ℋ)`, attained at the singleton decomposition `[G]`. -/
theorem lem_cone (F : Type*) [CommSemiring F] {V : Type*}
    [Fintype V] [DecidableEq V] (G : FracGraph V) :
    IsLeast {x : ℝ | ∃ ℋ : List (FracGraph V), ℋ.sum = G ∧ x = conicDecompExp F ℋ}
      (fracGraphExponent F G) ∧
    fracGraphExponent F G =
      sInf {x : ℝ | ∃ ℋ : List (FracGraph V), ℋ.sum = G ∧ x = conicDecompExp F ℋ} := by
  have hleast : IsLeast {x : ℝ | ∃ ℋ : List (FracGraph V), ℋ.sum = G ∧ x = conicDecompExp F ℋ}
      (fracGraphExponent F G) := by
    refine ⟨⟨[G], by simp, by simp [conicDecompExp]⟩, ?_⟩
    rintro x ⟨ℋ, rfl, rfl⟩
    exact fracGraphExponent_list_sum_le F ℋ
  exact ⟨hleast, hleast.csInf_eq.symm⟩

/-! ### `t`-Triangles `Δ_{d, t}(i, j, k)` and `ω(Δ_{d, t}(i, j, k)) = ω(t)` -/

/-- The `t`-triangle `Δ_{d, t}(i, j, k)`: fractional graph on `Fin d` with weight `t` on `{j, k}`
and weight `1` on `{i, j}` and `{i, k}` (for pairwise distinct `i, j, k : Fin d`). -/
@[expose, simps weight] def tTriangle (d : ℕ) (t : ℚ) (ht : 0 ≤ t) (i j k : Fin d)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : FracGraph (Fin d) where
  weight e :=
    if e = s(j, k) then t
    else if e = s(i, j) ∨ e = s(i, k) then 1
    else 0
  nonneg e := by split_ifs <;> linarith
  loopless v := by
    have h1 : s(v, v) ≠ s(j, k) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hjk (h1.symm.trans h2)
      · exact hjk (h2.symm.trans h1)
    have h2 : s(v, v) ≠ s(i, j) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hij (h1.symm.trans h2)
      · exact hij (h2.symm.trans h1)
    have h3 : s(v, v) ≠ s(i, k) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hik (h1.symm.trans h2)
      · exact hik (h2.symm.trans h1)
    simp [h1, h2, h3]

/-- The fractional graph exponent of a `t`-triangle `Δ_{d, t}(i, j, k)` equals the rectangular
matrix multiplication exponent `ω(t)` (`main.tex:1693-1704`). -/
theorem fracGraphExponent_tTriangle (F : Type*) [CommSemiring F] {d : ℕ} {t : ℚ} (ht : 0 ≤ t)
    {i j k : Fin d} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    fracGraphExponent F (tTriangle d t ht i j k hij hik hjk) = rectMatMulExp F (t : ℝ) := by
  let r : ℕ := t.num.natAbs
  let s : ℕ := t.den
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero t.den_nz
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  have hdvd : ∀ e : Sym2 (Fin d), ((tTriangle d t ht i j k hij hik hjk).weight e).den ∣ s := by
    intro e
    dsimp only [tTriangle]
    split_ifs
    · exact dvd_rfl
    · simp
    · simp
  rw [rem_omega_frac_def F _ hs1 hdvd]
  let embFun : Fin 3 → Fin d := fun a => match a with | 0 => j | 1 => k | 2 => i
  have hemb_inj : Function.Injective embFun := by
    intro a b h
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd h hij | exact absurd h hik | exact absurd h hjk |
        exact absurd h.symm hij | exact absurd h.symm hik | exact absurd h.symm hjk
  let emb : Fin 3 ↪ Fin d := ⟨embFun, hemb_inj⟩
  have hne_jk_ij : s(j, k) ≠ s(i, j) := fun h => by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hij h1.symm
    · exact hik h2.symm
  have hne_jk_ik : s(j, k) ≠ s(i, k) := fun h => by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hij h1.symm
    · exact hik h2.symm
  have hne_ij_ik : s(i, j) ≠ s(i, k) := fun h => by
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hjk h2
    · exact hik h1
  have hiso : ((tTriangle d t ht i j k hij hik hjk).toMultigraph s).IsIso
      ((rectTriangle r s).embed emb) := by
    refine FinMultigraph.isIso_of_mult_eq _ _ fun e => ?_
    rw [FracGraph.mult_toMultigraph]
    have hR : ∀ x : Fin (r + s + s),
        s(((rectTriangle r s).embed emb).u x, ((rectTriangle r s).embed emb).v x) =
          if x.1 < r then s(j, k)
          else if x.1 < r + s then s(i, j)
          else s(i, k) := by
      intro x
      simp only [FinMultigraph.embed_u, FinMultigraph.embed_v, rectTriangle_u, rectTriangle_v,
        emb, embFun, Function.Embedding.coeFn_mk]
      split_ifs with h1 h2
      · rfl
      · exact Sym2.eq_swap
      · exact Sym2.eq_swap
    simp_rw [hR]
    dsimp only [tTriangle]
    by_cases he1 : e = s(j, k)
    · subst he1
      simp only [↓reduceIte, scaledNat, s, r, Nat.div_self hs1, one_mul]
      have hf : (Finset.univ.filter fun x : Fin (r + s + s) =>
          (if x.1 < r then s(j, k) else if x.1 < r + s then s(i, j) else s(i, k)) = s(j, k)) =
          Finset.univ.filter fun x : Fin (r + s + s) => x.1 < r := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h1 h2
        · simp [h1]
        · simp [h1, hne_jk_ij.symm]
        · simp [h1, hne_jk_ik.symm]
      rw [hf, ← Fintype.card_subtype]
      have hc := Fintype.card_congr
        ({ toFun := fun ⟨x, hx⟩ => ⟨x.1, hx⟩
           invFun := fun k => ⟨⟨k.1, by omega⟩, k.2⟩
           left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
           right_inv := fun ⟨_, _⟩ => rfl } :
          {x : Fin (r + s + s) // x.1 < r} ≃ Fin r)
      simpa [Fintype.card_fin] using hc.symm
    · by_cases he2 : e = s(i, j)
      · subst he2
        simp only [he1, ↓reduceIte, true_or, scaledNat, Rat.den_one, Nat.div_one, Rat.num_one,
          Int.natAbs_one, mul_one]
        have hf : (Finset.univ.filter fun x : Fin (r + s + s) =>
            (if x.1 < r then s(j, k) else if x.1 < r + s then s(i, j) else s(i, k)) = s(i, j)) =
            Finset.univ.filter fun x : Fin (r + s + s) => r ≤ x.1 ∧ x.1 < r + s := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h1 h2
          · simp [hne_jk_ij, show ¬ r ≤ x.1 by omega]
          · simp [h2, show r ≤ x.1 by omega]
          · simp [hne_ij_ik.symm, h2]
        rw [hf, ← Fintype.card_subtype]
        have hc := Fintype.card_congr
          ({ toFun := fun ⟨x, hx⟩ => ⟨x.1 - r, by have := hx.2; omega⟩
             invFun := fun k => ⟨⟨r + k.1, by have := k.2; omega⟩,
               ⟨Nat.le_add_right r k.1, Nat.add_lt_add_left k.2 r⟩⟩
             left_inv := fun ⟨⟨a, ha⟩, h1, h2⟩ => by
               apply Subtype.ext; apply Fin.ext; dsimp only at h1 h2 ⊢; omega
             right_inv := fun ⟨a, ha⟩ => by apply Fin.ext; dsimp only; omega } :
            {x : Fin (r + s + s) // r ≤ x.1 ∧ x.1 < r + s} ≃ Fin s)
        simpa [Fintype.card_fin] using hc.symm
      · by_cases he3 : e = s(i, k)
        · subst he3
          simp only [he1, ↓reduceIte, or_true, scaledNat, Rat.den_one, Nat.div_one, Rat.num_one,
            Int.natAbs_one, mul_one]
          have hf : (Finset.univ.filter fun x : Fin (r + s + s) =>
              (if x.1 < r then s(j, k) else if x.1 < r + s then s(i, j) else s(i, k)) = s(i, k)) =
              Finset.univ.filter fun x : Fin (r + s + s) => r + s ≤ x.1 := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with h1 h2
            · simp [hne_jk_ik, show ¬ r + s ≤ x.1 by omega]
            · simp [hne_ij_ik, show ¬ r + s ≤ x.1 by omega]
            · simp [show r + s ≤ x.1 by omega]
          rw [hf, ← Fintype.card_subtype]
          have hc := Fintype.card_congr
            ({ toFun := fun ⟨x, hx⟩ => ⟨x.1 - (r + s), by have := x.2; omega⟩
               invFun := fun k => ⟨⟨r + s + k.1, by have := k.2; omega⟩,
                 Nat.le_add_right (r + s) k.1⟩
               left_inv := fun ⟨⟨a, ha⟩, h1⟩ => by
                 apply Subtype.ext; apply Fin.ext; dsimp only at h1 ⊢; omega
               right_inv := fun ⟨a, ha⟩ => by apply Fin.ext; dsimp only; omega } :
              {x : Fin (r + s + s) // r + s ≤ x.1} ≃ Fin s)
          simpa [Fintype.card_fin] using hc.symm
        · simp only [he1, he2, he3, or_self, ↓reduceIte, scaledNat, Rat.num_zero, Int.natAbs_zero,
            mul_zero]
          symm
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x _
          split_ifs
          · exact Ne.symm he1
          · exact Ne.symm he2
          · exact Ne.symm he3
  rw [graphExponent_iso F hiso, graphExponent_embed F emb, graphExponent_rectTriangle F hs1,
    mul_div_cancel_left₀ _ hs_pos.ne']
  have htr : ((r : ℝ) / (s : ℝ)) = (t : ℝ) := by
    have hnum : ((r : ℕ) : ℝ) = (t.num : ℝ) := by
      dsimp only [r]
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr ht)]
    rw [hnum, Rat.cast_def]
  rw [htr]

end Papers.arxiv_2602_11975
