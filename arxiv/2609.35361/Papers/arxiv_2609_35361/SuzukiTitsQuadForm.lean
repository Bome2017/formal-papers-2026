module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddie Illingworth, Raphael Steiner,
   "Disproof of the dominating Hadwiger conjecture", arXiv:2609.35361,
   https://arxiv.org/abs/2609.35361. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35361.SuzukiTitsGraph

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finset.Card

/-!
# Quadratic Form, Pair Parametrization, and Triple Polynomials for `ST_q`

This module formalizes the algebraic foundations for common neighborhoods in `suzukiTitsGraph h`
over `𝔽_q` (`q = 2 ^ (2 * h + 1)`):

1. **Quadratic form `Q`**: `suzukiTitsQuadForm`, homogeneity, and characterization of adjacency
   to `0` for vectors with nonzero first coordinate.
2. **Parametrization `p(s, t)` and part `(e)`**: `commonNeighborParam`, injectivity, bijection
   with the common neighborhood of `0` and `e3`, and `q * (q - 1)` common neighbors for every
   non-adjacent pair of distinct vertices.
3. **Triple common-neighbor polynomial system**: `tripPolyL`, `tripPolyA`, `tripPolyB`,
   `tripPolyC`, the triple common-neighbor equation, total degree bounds, explicit expansions,
   monomial coefficients of `tripPolyC`, and evaluations at `(0, 0)`.

## Main declarations

- `Papers.arxiv_2609_35361.suzukiTitsQuadForm`,
  `Papers.arxiv_2609_35361.suzukiTitsQuadForm_eq_zero_of_adj_zero`,
  `Papers.arxiv_2609_35361.adj_zero_iff_suzukiTitsQuadForm_eq_zero_of_ne_zero`.
- `Papers.arxiv_2609_35361.commonNeighborParam`,
  `Papers.arxiv_2609_35361.commonNeighborParam_injective`,
  `Papers.arxiv_2609_35361.mem_commonNeighbors_zero_e3_iff`,
  `Papers.arxiv_2609_35361.natCard_commonNeighbors_zero_e3`,
  `Papers.arxiv_2609_35361.card_commonNeighbors_zero_e3`,
  `Papers.arxiv_2609_35361.natCard_commonNeighbors_of_not_adj`,
  `Papers.arxiv_2609_35361.card_commonNeighbors_of_not_adj`.
- `Papers.arxiv_2609_35361.tripPolyL`, `Papers.arxiv_2609_35361.tripPolyA`,
  `Papers.arxiv_2609_35361.tripPolyB`, `Papers.arxiv_2609_35361.tripPolyC`,
  `Papers.arxiv_2609_35361.trip_commonNeighbor_equation`,
  `Papers.arxiv_2609_35361.totalDegree_tripPolyA_le`,
  `Papers.arxiv_2609_35361.totalDegree_tripPolyB_le`,
  `Papers.arxiv_2609_35361.totalDegree_tripPolyC_le`,
  `Papers.arxiv_2609_35361.tripPolyA_eq`, `Papers.arxiv_2609_35361.tripPolyB_eq`.

## Source correspondence

- `main.tex`, Section 2 (`\label{lem:suzukitits}` part `(e)`) and
  Appendix A (`\label{app:Suzuki-Tits}`, and proof of part `(e)`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_35361

noncomputable section

private abbrev Fq (h : ℕ) := GaloisField 2 (2 * h + 1)
private abbrev Vec4 (h : ℕ) := Fin 4 → GaloisField 2 (2 * h + 1)
private abbrev Poly2 (h : ℕ) := MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1))

private lemma fq_two (h : ℕ) : (2 : Fq h) = 0 := CharTwo.two_eq_zero

private lemma poly_two (h : ℕ) : (2 : Poly2 h) = 0 := by
  rw [show (2 : Poly2 h) = MvPolynomial.C 2 from rfl, fq_two, map_zero]

private lemma adj_iff_adj_zero_add (h : ℕ) (x y : Vec4 h) :
    (suzukiTitsGraph h).Adj x y ↔ (suzukiTitsGraph h).Adj 0 (x + y) := by
  simp only [suzukiTitsGraph_adj_iff, zero_add]

private lemma eq_e4_of_mem_directions_zero (h : ℕ) {d : Vec4 h}
    (hd : d ∈ suzukiTitsDirections h) (hd0 : d 0 = 0) : d = vec4 0 0 0 1 := by
  rcases (mem_suzukiTitsDirections_iff h d).mp hd with rfl | ⟨a, b, rfl⟩
  · rfl
  · simp at hd0

/-! ### 1. Quadratic form `Q` -/

/-- The quadratic form `Q(x, y, z, w) = x^(σ + 1) * w + y^(σ + 2) + σ(x) * y * z + x^2 * σ(z)`
over `GaloisField 2 (2 * h + 1)`, where `σ = titsPow h = 2 ^ (h + 1)`. -/
def suzukiTitsQuadForm (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    GaloisField 2 (2 * h + 1) :=
  v 0 ^ (titsPow h + 1) * v 3 + v 1 ^ (titsPow h + 2) +
    titsAutomorphism h (v 0) * v 1 * v 2 + v 0 ^ 2 * titsAutomorphism h (v 2)

/-- Definitional unfolding of `suzukiTitsQuadForm`. -/
theorem suzukiTitsQuadForm_def (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    suzukiTitsQuadForm h v =
      v 0 ^ (titsPow h + 1) * v 3 + v 1 ^ (titsPow h + 2) +
        titsAutomorphism h (v 0) * v 1 * v 2 + v 0 ^ 2 * titsAutomorphism h (v 2) := rfl

/-- Evaluation of `suzukiTitsQuadForm` on `vec4 x y z w`. -/
@[simp]
theorem suzukiTitsQuadForm_vec4 (h : ℕ) (x y z w : GaloisField 2 (2 * h + 1)) :
    suzukiTitsQuadForm h (vec4 x y z w) =
      x ^ (titsPow h + 1) * w + y ^ (titsPow h + 2) +
        titsAutomorphism h x * y * z + x ^ 2 * titsAutomorphism h z := rfl

/-- `suzukiTitsQuadForm h` is homogeneous of degree `titsPow h + 2`. -/
theorem suzukiTitsQuadForm_smul (h : ℕ) (c : GaloisField 2 (2 * h + 1))
    (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    suzukiTitsQuadForm h (c • v) = c ^ (titsPow h + 2) * suzukiTitsQuadForm h v := by
  rw [eq_vec4 v, smul_vec4, suzukiTitsQuadForm_vec4, suzukiTitsQuadForm_vec4]
  have hc1 : titsAutomorphism h c * c ^ 2 = c ^ (titsPow h + 2) := by
    rw [titsAutomorphism_apply, ← titsPow_def, ← pow_add]
  have hc2 : c ^ 2 * titsAutomorphism h c = c ^ (titsPow h + 2) :=
    (mul_comm (c ^ 2) (titsAutomorphism h c)).trans hc1
  simp only [smul_eq_mul, mul_pow, map_mul]
  rw [show (c ^ (titsPow h + 1) * v 0 ^ (titsPow h + 1)) * (c * v 3) =
      (c ^ (titsPow h + 1) * c) * (v 0 ^ (titsPow h + 1) * v 3) by ring, ← pow_succ,
    show (titsAutomorphism h c * titsAutomorphism h (v 0)) * (c * v 1) * (c * v 2) =
      (titsAutomorphism h c * c ^ 2) * (titsAutomorphism h (v 0) * v 1 * v 2) by ring, hc1,
    show (c ^ 2 * v 0 ^ 2) * (titsAutomorphism h c * titsAutomorphism h (v 2)) =
      (c ^ 2 * titsAutomorphism h c) * (v 0 ^ 2 * titsAutomorphism h (v 2)) by ring, hc2]
  ring

/-- Every neighbor `v` of `0` in `suzukiTitsGraph h` satisfies `suzukiTitsQuadForm h v = 0`. -/
theorem suzukiTitsQuadForm_eq_zero_of_adj_zero (h : ℕ)
    {v : Fin 4 → GaloisField 2 (2 * h + 1)} (hv : (suzukiTitsGraph h).Adj 0 v) :
    suzukiTitsQuadForm h v = 0 := by
  rw [suzukiTitsGraph_adj_iff] at hv
  rcases hv with ⟨c, d, hd, hsum⟩
  have hsum' : v = (c : Fq h) • d := by simpa only [zero_add] using hsum
  rw [hsum', suzukiTitsQuadForm_smul]
  rcases (mem_suzukiTitsDirections_iff h d).mp hd with rfl | ⟨a, b, rfl⟩
  · simp
  · have hd0 : suzukiTitsQuadForm h (vec4 1 a b (suzukiTitsPoly h a b)) = 0 := by
      rw [suzukiTitsQuadForm_vec4, suzukiTitsPoly_def]
      simp only [one_pow, one_mul, map_one]; ring_nf; simp [fq_two]
    rw [hd0, mul_zero]

/-- For `v` with `v 0 ≠ 0`, `v` is adjacent to `0` in `suzukiTitsGraph h` if and only if
`suzukiTitsQuadForm h v = 0`. -/
theorem adj_zero_iff_suzukiTitsQuadForm_eq_zero_of_ne_zero (h : ℕ)
    {v : Fin 4 → GaloisField 2 (2 * h + 1)} (hv0 : v 0 ≠ 0) :
    (suzukiTitsGraph h).Adj 0 v ↔ suzukiTitsQuadForm h v = 0 := by
  refine ⟨suzukiTitsQuadForm_eq_zero_of_adj_zero h, fun hQ ↦ ?_⟩
  obtain ⟨x, y, z, w, rfl⟩ : ∃ x y z w, v = vec4 x y z w := ⟨v 0, v 1, v 2, v 3, eq_vec4 v⟩
  rw [vec4_zero] at hv0
  let c : (Fq h)ˣ := Units.mk0 x hv0
  have hv_smul : vec4 x y z w = (c : Fq h) • vec4 1 (y / x) (z / x) (w / x) := by
    rw [smul_vec4, vec4_ext_iff]
    exact ⟨by simp [c], by simp [c, mul_div_cancel₀ _ hv0],
      by simp [c, mul_div_cancel₀ _ hv0], by simp [c, mul_div_cancel₀ _ hv0]⟩
  have hQ' : x ^ (titsPow h + 2) * (w / x + suzukiTitsPoly h (y / x) (z / x)) = 0 := by
    have hsm := suzukiTitsQuadForm_smul h (c : Fq h) (vec4 1 (y / x) (z / x) (w / x))
    rw [← hv_smul, hQ] at hsm
    change 0 = x ^ (titsPow h + 2) * suzukiTitsQuadForm h (vec4 1 (y / x) (z / x) (w / x)) at hsm
    rw [suzukiTitsQuadForm_vec4] at hsm; rw [suzukiTitsPoly_def]
    simp only [one_pow, one_mul, map_one] at hsm; linear_combination -hsm
  have hw : w / x = suzukiTitsPoly h (y / x) (z / x) :=
    CharTwo.add_eq_zero.mp ((mul_eq_zero.mp hQ').resolve_left (pow_ne_zero _ hv0))
  rw [suzukiTitsGraph_adj_iff]
  refine ⟨c, vec4 1 (y / x) (z / x) (suzukiTitsPoly h (y / x) (z / x)),
    (mem_suzukiTitsDirections_iff h _).mpr (Or.inr ⟨y / x, z / x, rfl⟩), ?_⟩
  rw [zero_add, ← hw]; exact hv_smul

/-! ### 2. Parametrization `p(s, t)` and part `(e)` -/

/-- Parametrization `p(s, t) = (s^(σ + 1), σ(s), t, (1 + t + σ(t)) / s)` of the common
neighbors of `0` and `e3` in `suzukiTitsGraph h`. -/
def commonNeighborParam (h : ℕ) (s : (GaloisField 2 (2 * h + 1))ˣ)
    (t : GaloisField 2 (2 * h + 1)) : Fin 4 → GaloisField 2 (2 * h + 1) :=
  vec4 ((s : GaloisField 2 (2 * h + 1)) ^ (titsPow h + 1))
    (titsAutomorphism h (s : GaloisField 2 (2 * h + 1))) t
    ((1 + t + titsAutomorphism h t) / (s : GaloisField 2 (2 * h + 1)))

/-- Definitional unfolding of `commonNeighborParam`. -/
theorem commonNeighborParam_def (h : ℕ) (s : (GaloisField 2 (2 * h + 1))ˣ)
    (t : GaloisField 2 (2 * h + 1)) :
    commonNeighborParam h s t =
      vec4 ((s : GaloisField 2 (2 * h + 1)) ^ (titsPow h + 1))
        (titsAutomorphism h (s : GaloisField 2 (2 * h + 1))) t
        ((1 + t + titsAutomorphism h t) / (s : GaloisField 2 (2 * h + 1))) := rfl

/-- Adding `e3` to `commonNeighborParam h s t` shifts `t` to `t + 1`. -/
@[simp]
theorem commonNeighborParam_add_e3 (h : ℕ) (s : (GaloisField 2 (2 * h + 1))ˣ)
    (t : GaloisField 2 (2 * h + 1)) :
    commonNeighborParam h s t + e3 = commonNeighborParam h s (t + 1) := by
  rw [commonNeighborParam_def, commonNeighborParam_def, e3_def, vec4_add, vec4_ext_iff]
  refine ⟨add_zero _, add_zero _, rfl, ?_⟩
  rw [add_zero, map_add, map_one]
  refine congrArg (· / (s : Fq h)) ?_
  rw [show (1 + (t + 1) + (titsAutomorphism h t + 1) : Fq h) =
      (2 : Fq h) + (1 + t + titsAutomorphism h t) by ring, fq_two, zero_add]

/-- The parametrization `(s, t) ↦ commonNeighborParam h s t` is injective. -/
theorem commonNeighborParam_injective (h : ℕ) :
    Function.Injective
      (fun p : (GaloisField 2 (2 * h + 1))ˣ × GaloisField 2 (2 * h + 1) ↦
        commonNeighborParam h p.1 p.2) := by
  rintro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ h12
  change commonNeighborParam h s₁ t₁ = commonNeighborParam h s₂ t₂ at h12
  rw [commonNeighborParam_def, commonNeighborParam_def, vec4_ext_iff] at h12
  exact Prod.ext (Units.ext (titsAutomorphism_injective h h12.2.1)) h12.2.2.1

private lemma commonNeighborParam_quadForm (h : ℕ) (s : (Fq h)ˣ) (t : Fq h) :
    suzukiTitsQuadForm h (commonNeighborParam h s t) = 0 := by
  rw [commonNeighborParam_def, suzukiTitsQuadForm_vec4]
  set u : Fq h := (s : Fq h); have hu : u ≠ 0 := s.ne_zero
  have huσ1 : u ^ (titsPow h + 1) = u * titsAutomorphism h u := by
    rw [titsAutomorphism_apply, ← titsPow_def, pow_add, pow_one, mul_comm]
  have hσ_uσ1 : titsAutomorphism h (u ^ (titsPow h + 1)) = u ^ 2 * titsAutomorphism h u := by
    rw [huσ1, map_mul, titsAutomorphism_titsAutomorphism, mul_comm (titsAutomorphism h u)]
  have huσ2 : titsAutomorphism h u ^ (titsPow h + 2) = u ^ 2 * titsAutomorphism h u ^ 2 := by
    rw [titsPow_def, pow_add, ← titsAutomorphism_apply h (titsAutomorphism h u),
      titsAutomorphism_titsAutomorphism]
  have hterm1 : (u ^ (titsPow h + 1)) ^ (titsPow h + 1) * ((1 + t + titsAutomorphism h t) / u) =
      u ^ 2 * titsAutomorphism h u ^ 2 * (1 + t + titsAutomorphism h t) := by
    rw [huσ1, mul_pow, pow_succ, pow_succ, titsPow_def,
      ← titsAutomorphism_apply h u, ← titsAutomorphism_apply h (titsAutomorphism h u),
      titsAutomorphism_titsAutomorphism]
    field_simp
  have hterm3 : titsAutomorphism h (u ^ (titsPow h + 1)) * titsAutomorphism h u * t =
      u ^ 2 * titsAutomorphism h u ^ 2 * t := by rw [hσ_uσ1]; ring
  have hterm4 : (u ^ (titsPow h + 1)) ^ 2 * titsAutomorphism h t =
      u ^ 2 * titsAutomorphism h u ^ 2 * titsAutomorphism h t := by rw [huσ1, mul_pow]
  rw [hterm1, huσ2, hterm3, hterm4]; ring_nf; simp [fq_two]

/-- A vertex `v` is a common neighbor of `0` and `e3` in `suzukiTitsGraph h` if and only if
`v = commonNeighborParam h s t` for some `s : (𝔽_q)ˣ` and `t : 𝔽_q`. -/
theorem mem_commonNeighbors_zero_e3_iff (h : ℕ)
    (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    v ∈ (suzukiTitsGraph h).commonNeighbors 0 e3 ↔
      ∃ s t, commonNeighborParam h s t = v := by
  rw [SimpleGraph.mem_commonNeighbors]
  constructor
  · rintro ⟨h0v, he3v⟩
    have hv0 : v 0 ≠ 0 := by
      intro hv0_eq
      rw [suzukiTitsGraph_adj_iff] at h0v he3v
      rcases h0v with ⟨c, d, hd, hsum⟩
      have hsum0 : v = (c : Fq h) • d := by simpa only [zero_add] using hsum
      have hd_eq : d = vec4 0 0 0 1 := eq_e4_of_mem_directions_zero h hd (by
        have h0' := congrFun hsum0 0; rw [hv0_eq, Pi.smul_apply, smul_eq_mul] at h0'
        exact (mul_eq_zero.mp h0'.symm).resolve_left c.ne_zero)
      have hv_eq : v = vec4 0 0 0 (c : Fq h) := by
        rw [hsum0, hd_eq, smul_vec4, smul_zero, smul_eq_mul, mul_one]
      rcases he3v with ⟨c', d', hd', hsum'⟩
      have hd'_eq : d' = vec4 0 0 0 1 := eq_e4_of_mem_directions_zero h hd' (by
        have h0' := congrFun hsum' 0
        rw [Pi.add_apply, e3_def, vec4_zero, hv_eq, vec4_zero, zero_add,
          Pi.smul_apply, smul_eq_mul] at h0'
        exact (mul_eq_zero.mp h0'.symm).resolve_left c'.ne_zero)
      have h2' := congrFun hsum' 2
      rw [Pi.add_apply, e3_def, vec4_two, hv_eq, vec4_two, add_zero, hd'_eq,
        Pi.smul_apply, vec4_two, smul_eq_mul, mul_zero] at h2'
      exact one_ne_zero h2'
    have hQv : suzukiTitsQuadForm h v = 0 := suzukiTitsQuadForm_eq_zero_of_adj_zero h h0v
    have hQve3 : suzukiTitsQuadForm h (v + e3) = 0 := by
      rw [adj_iff_adj_zero_add, add_comm e3 v] at he3v
      exact suzukiTitsQuadForm_eq_zero_of_adj_zero h he3v
    set x := v 0; set y := v 1; set z := v 2; set w := v 3
    have hQv' : suzukiTitsQuadForm h (vec4 x y z w) = 0 := by rw [← eq_vec4 v]; exact hQv
    rw [suzukiTitsQuadForm_vec4] at hQv'
    have hdiff : titsAutomorphism h x * y + x ^ 2 = 0 := by
      have h1 : suzukiTitsQuadForm h (v + e3) = suzukiTitsQuadForm h (vec4 x y (z + 1) w) := by
        rw [eq_vec4 v, e3_def, vec4_add, add_zero, add_zero, add_zero]
      rw [h1, suzukiTitsQuadForm_vec4, map_add, map_one,
        mul_add, mul_one, mul_add, mul_one] at hQve3
      linear_combination hQve3 - hQv'
    let s : (Fq h)ˣ := Units.mk0 (x ^ (2 ^ (h + 1) - 1)) (pow_ne_zero _ hv0)
    have hs_pow : (s : Fq h) ^ (titsPow h + 1) = x := by
      change (x ^ (2 ^ (h + 1) - 1)) ^ (titsPow h + 1) = x
      rw [titsPow_def]; exact pow_titsSubOne_titsAddOne h x
    have hy_eq : y = titsAutomorphism h (s : Fq h) := by
      have hxσ : titsAutomorphism h x = (s : Fq h) ^ 2 * titsAutomorphism h (s : Fq h) := by
        rw [← hs_pow, titsPow_def, pow_add, pow_one, map_mul,
          ← titsAutomorphism_apply h (s : Fq h), titsAutomorphism_titsAutomorphism,
          mul_comm ((s : Fq h) ^ 2)]
      have hx2 : x ^ 2 = (s : Fq h) ^ 2 * titsAutomorphism h (s : Fq h) ^ 2 := by
        rw [← hs_pow, titsPow_def, pow_add, pow_one, ← titsAutomorphism_apply, mul_pow,
          mul_comm ((s : Fq h) ^ 2)]
      rw [hxσ, hx2] at hdiff
      have hne0 : (s : Fq h) ^ 2 * titsAutomorphism h (s : Fq h) ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 s.ne_zero)
          ((map_ne_zero_iff (titsAutomorphism h) (titsAutomorphism_injective h)).mpr s.ne_zero)
      exact CharTwo.add_eq_zero.mp
        ((mul_eq_zero.mp (by linear_combination hdiff)).resolve_left hne0)
    refine ⟨s, z, ?_⟩
    rw [commonNeighborParam_def, hs_pow, ← hy_eq]
    have hw_eq : (1 + z + titsAutomorphism h z) / (s : Fq h) = w := by
      have hQp : suzukiTitsQuadForm h (commonNeighborParam h s z) = 0 :=
        commonNeighborParam_quadForm h s z
      rw [commonNeighborParam_def, hs_pow, ← hy_eq, suzukiTitsQuadForm_vec4] at hQp
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by
        linear_combination hQp - hQv' : x ^ (titsPow h + 1) *
          ((1 + z + titsAutomorphism h z) / (s : Fq h) - w) = 0)).resolve_left (pow_ne_zero _ hv0))
    rw [hw_eq, ← eq_vec4 v]
  · rintro ⟨s, t, rfl⟩
    refine ⟨(adj_zero_iff_suzukiTitsQuadForm_eq_zero_of_ne_zero h ?_).mpr
      (commonNeighborParam_quadForm h s t), ?_⟩
    · rw [commonNeighborParam_def, vec4_zero]; exact pow_ne_zero _ s.ne_zero
    · rw [adj_iff_adj_zero_add, add_comm e3 (commonNeighborParam h s t), commonNeighborParam_add_e3]
      refine (adj_zero_iff_suzukiTitsQuadForm_eq_zero_of_ne_zero h ?_).mpr
        (commonNeighborParam_quadForm h s (t + 1))
      rw [commonNeighborParam_def, vec4_zero]; exact pow_ne_zero _ s.ne_zero

/-- `Nat.card` of the common neighborhood of `0` and `e3` in `suzukiTitsGraph h`. -/
theorem natCard_commonNeighbors_zero_e3 (h : ℕ) :
    Nat.card ((suzukiTitsGraph h).commonNeighbors 0 e3) =
      2 ^ (2 * h + 1) * (2 ^ (2 * h + 1) - 1) := by
  let _ : Fintype (Fq h) := Fintype.ofFinite _
  let _ : DecidableEq (Fq h) := Classical.decEq _
  have hFq : Fintype.card (Fq h) = 2 ^ (2 * h + 1) :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 (2 * h + 1) (by omega))
  have hFqu : Fintype.card (Fq h)ˣ = 2 ^ (2 * h + 1) - 1 := by rw [Fintype.card_units, hFq]
  let e : (Fq h)ˣ × Fq h ≃ (suzukiTitsGraph h).commonNeighbors 0 e3 :=
    Equiv.ofBijective
      (fun p ↦ ⟨commonNeighborParam h p.1 p.2,
        (mem_commonNeighbors_zero_e3_iff h _).mpr ⟨p.1, p.2, rfl⟩⟩)
      ⟨fun _ _ h12 ↦ commonNeighborParam_injective h (congrArg Subtype.val h12),
       fun ⟨v, hv⟩ ↦ by
         obtain ⟨s, t, rfl⟩ := (mem_commonNeighbors_zero_e3_iff h v).mp hv; exact ⟨(s, t), rfl⟩⟩
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    hFq, hFqu, mul_comm]

/-- Cardinality of the common neighborhood of `0` and `e3` in `suzukiTitsGraph h`. -/
theorem card_commonNeighbors_zero_e3 (h : ℕ)
    [Fintype (GaloisField 2 (2 * h + 1))]
    [DecidablePred fun v : Fin 4 → GaloisField 2 (2 * h + 1) ↦
      v ∈ (suzukiTitsGraph h).commonNeighbors 0 e3] :
    (Finset.univ.filter fun v ↦ v ∈ (suzukiTitsGraph h).commonNeighbors 0 e3).card =
      2 ^ (2 * h + 1) * (2 ^ (2 * h + 1) - 1) := by
  rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]; exact natCard_commonNeighbors_zero_e3 h

/-- `Nat.card` of the common neighborhood of any pair of distinct non-adjacent vertices in
`suzukiTitsGraph h` (part `(e)`). -/
theorem natCard_commonNeighbors_of_not_adj (h : ℕ)
    {x y : Fin 4 → GaloisField 2 (2 * h + 1)}
    (hne : x ≠ y) (hxy : ¬ (suzukiTitsGraph h).Adj x y) :
    Nat.card ((suzukiTitsGraph h).commonNeighbors x y) =
      2 ^ (2 * h + 1) * (2 ^ (2 * h + 1) - 1) := by
  obtain ⟨φ, hφx, hφy⟩ := coArcTransitive_suzukiTitsGraph h hne hxy
    e3_ne_zero.symm (not_adj_zero_e3 h)
  let e : (suzukiTitsGraph h).commonNeighbors x y ≃ (suzukiTitsGraph h).commonNeighbors 0 e3 :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨φ w, ⟨hφx ▸ φ.map_rel_iff.mpr hw.1, hφy ▸ φ.map_rel_iff.mpr hw.2⟩⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨φ.symm w,
        ⟨by have h1 := φ.symm.map_rel_iff.mpr hw.1; rwa [φ.symm_apply_eq.mpr hφx.symm] at h1,
         by have h2 := φ.symm.map_rel_iff.mpr hw.2; rwa [φ.symm_apply_eq.mpr hφy.symm] at h2⟩⟩
      left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (φ.symm_apply_apply w)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (φ.apply_symm_apply w) }
  rw [Nat.card_congr e, natCard_commonNeighbors_zero_e3]

/-- Cardinality of the common neighborhood of any pair of distinct non-adjacent vertices in
`suzukiTitsGraph h` is `q * (q - 1)` where `q = 2 ^ (2 * h + 1)` (part `(e)`). -/
theorem card_commonNeighbors_of_not_adj (h : ℕ)
    {x y : Fin 4 → GaloisField 2 (2 * h + 1)}
    (hne : x ≠ y) (hxy : ¬ (suzukiTitsGraph h).Adj x y)
    [Fintype (GaloisField 2 (2 * h + 1))]
    [DecidablePred fun v : Fin 4 → GaloisField 2 (2 * h + 1) ↦
      v ∈ (suzukiTitsGraph h).commonNeighbors x y] :
    (Finset.univ.filter fun v ↦ v ∈ (suzukiTitsGraph h).commonNeighbors x y).card =
      2 ^ (2 * h + 1) * (2 ^ (2 * h + 1) - 1) := by
  rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
  exact natCard_commonNeighbors_of_not_adj h hne hxy

/-! ### 3. Triple common-neighbor polynomial system -/

/-- Auxiliary bivariate polynomial `ℓ_v(X₀, X₁) = v₀ + X₀ * X₁`. -/
def tripPolyL (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1)) :=
  MvPolynomial.C (v 0) + MvPolynomial.X 0 * MvPolynomial.X 1

/-- Definitional unfolding of `tripPolyL`. -/
theorem tripPolyL_def (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    tripPolyL h v = MvPolynomial.C (v 0) + MvPolynomial.X 0 * MvPolynomial.X 1 := rfl

/-- Bivariate polynomial `A_v(X₀, X₁) = (v₀ * X₀ + σ(v₀)) * ℓ_v(X₀, X₁)`. -/
def tripPolyA (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1)) :=
  (MvPolynomial.C (v 0) * MvPolynomial.X 0 + MvPolynomial.C (titsAutomorphism h (v 0))) *
    tripPolyL h v

/-- Definitional unfolding of `tripPolyA`. -/
theorem tripPolyA_def (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    tripPolyA h v =
      (MvPolynomial.C (v 0) * MvPolynomial.X 0 + MvPolynomial.C (titsAutomorphism h (v 0))) *
        tripPolyL h v := rfl

/-- Bivariate polynomial `B_v(X₀, X₁) = (v₀ + v₁ * X₀) * (ℓ_v)*(X₀, X₁)`. -/
def tripPolyB (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1)) :=
  (MvPolynomial.C (v 0) + MvPolynomial.C (v 1) * MvPolynomial.X 0) * titsStar h (tripPolyL h v)

/-- Definitional unfolding of `tripPolyB`. -/
theorem tripPolyB_def (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    tripPolyB h v =
      (MvPolynomial.C (v 0) + MvPolynomial.C (v 1) * MvPolynomial.X 0) *
        titsStar h (tripPolyL h v) := rfl

/-- Bivariate polynomial `C_v(X₀, X₁)` appearing in the triple common-neighbor equation. -/
def tripPolyC (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1)) :=
  (1 + MvPolynomial.C (v 3) * MvPolynomial.X 0) * tripPolyL h v * titsStar h (tripPolyL h v) +
    MvPolynomial.X 0 * (MvPolynomial.X 0 ^ 2 + MvPolynomial.C (titsAutomorphism h (v 1))) *
      (MvPolynomial.X 1 + MvPolynomial.C (v 1)) ^ 2 +
    MvPolynomial.C (v 2) * MvPolynomial.X 0 * (MvPolynomial.X 1 + MvPolynomial.C (v 1)) *
      titsStar h (tripPolyL h v) +
    MvPolynomial.C (titsAutomorphism h (v 2)) * MvPolynomial.X 0 * tripPolyL h v ^ 2

/-- Definitional unfolding of `tripPolyC`. -/
theorem tripPolyC_def (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    tripPolyC h v =
      (1 + MvPolynomial.C (v 3) * MvPolynomial.X 0) * tripPolyL h v * titsStar h (tripPolyL h v) +
        MvPolynomial.X 0 * (MvPolynomial.X 0 ^ 2 + MvPolynomial.C (titsAutomorphism h (v 1))) *
          (MvPolynomial.X 1 + MvPolynomial.C (v 1)) ^ 2 +
        MvPolynomial.C (v 2) * MvPolynomial.X 0 * (MvPolynomial.X 1 + MvPolynomial.C (v 1)) *
          titsStar h (tripPolyL h v) +
        MvPolynomial.C (titsAutomorphism h (v 2)) * MvPolynomial.X 0 * tripPolyL h v ^ 2 := rfl

@[simp]
private lemma titsStar_tripPolyL (h : ℕ) (v : Vec4 h) :
    titsStar h (tripPolyL h v) =
      MvPolynomial.C (titsAutomorphism h (v 0)) + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 := by
  rw [tripPolyL_def, map_add, map_mul, titsStar_C, titsStar_X_zero, titsStar_X_one,
    mul_comm (MvPolynomial.X 1)]

/-- If `commonNeighborParam h s t` is adjacent to `v` in `suzukiTitsGraph h`, then
`A_v(s, σ s) * σ t + B_v(s, σ s) * t + C_v(s, σ s) = 0`. -/
theorem trip_commonNeighbor_equation (h : ℕ)
    (s : (GaloisField 2 (2 * h + 1))ˣ) (t : GaloisField 2 (2 * h + 1))
    (v : Fin 4 → GaloisField 2 (2 * h + 1))
    (hadj : (suzukiTitsGraph h).Adj (commonNeighborParam h s t) v) :
    MvPolynomial.eval ![(s : GaloisField 2 (2 * h + 1)),
      titsAutomorphism h (s : GaloisField 2 (2 * h + 1))] (tripPolyA h v) *
        titsAutomorphism h t +
      MvPolynomial.eval ![(s : GaloisField 2 (2 * h + 1)),
        titsAutomorphism h (s : GaloisField 2 (2 * h + 1))] (tripPolyB h v) * t +
      MvPolynomial.eval ![(s : GaloisField 2 (2 * h + 1)),
        titsAutomorphism h (s : GaloisField 2 (2 * h + 1))] (tripPolyC h v) = 0 := by
  have hQ : suzukiTitsQuadForm h (commonNeighborParam h s t + v) = 0 :=
    suzukiTitsQuadForm_eq_zero_of_adj_zero h ((adj_iff_adj_zero_add h _ _).mp hadj)
  set u : Fq h := (s : Fq h); have hu : u ≠ 0 := s.ne_zero; set uσ := titsAutomorphism h u
  have huσ1 : u ^ (titsPow h + 1) = u * uσ := by
    dsimp only [uσ]; rw [titsAutomorphism_apply, ← titsPow_def, pow_add, pow_one, mul_comm]
  have hvec : commonNeighborParam h s t + v =
      vec4 (u * uσ + v 0) (uσ + v 1) (t + v 2) ((1 + t + titsAutomorphism h t) / u + v 3) := by
    rw [commonNeighborParam_def]
    conv_lhs => arg 2; rw [eq_vec4 v]
    rw [vec4_add]; dsimp only [u, uσ] at huσ1 ⊢; rw [huσ1]
  rw [hvec, suzukiTitsQuadForm_vec4] at hQ
  set L : Fq h := u * uσ + v 0; set Lstar : Fq h := u ^ 2 * uσ + titsAutomorphism h (v 0)
  have hLσ : titsAutomorphism h L = Lstar := by
    dsimp only [L, Lstar, uσ, u]
    rw [map_add, map_mul, titsAutomorphism_titsAutomorphism,
      mul_comm (titsAutomorphism h (s : Fq h))]
  have hLpow : L ^ (titsPow h + 1) = L * Lstar := by
    rw [titsPow_def, pow_add, pow_one, ← titsAutomorphism_apply, hLσ, mul_comm L]
  have h1 : (uσ + v 1) ^ (titsPow h + 2) =
      (u ^ 2 + titsAutomorphism h (v 1)) * (uσ + v 1) ^ 2 := by
    dsimp only [uσ]
    rw [titsPow_def, pow_add, ← titsAutomorphism_apply, map_add, titsAutomorphism_titsAutomorphism]
  rw [hLpow, hLσ, h1, map_add] at hQ
  have hdiv : u * ((1 + t + titsAutomorphism h t) / u + v 3) =
      1 + t + titsAutomorphism h t + u * v 3 := by rw [mul_add, mul_div_cancel₀ _ hu]
  have huQ' : L * Lstar * (1 + t + titsAutomorphism h t + u * v 3) +
      u * (u ^ 2 + titsAutomorphism h (v 1)) * (uσ + v 1) ^ 2 +
      u * Lstar * (uσ + v 1) * (t + v 2) +
      u * L ^ 2 * (titsAutomorphism h t + titsAutomorphism h (v 2)) = 0 := by
    linear_combination u * hQ - L * Lstar * hdiv
  have hevL : MvPolynomial.eval ![u, uσ] (tripPolyL h v) = L := by
    simp only [tripPolyL_def, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]; dsimp only [L]; ring
  have hevLstar : MvPolynomial.eval ![u, uσ] (titsStar h (tripPolyL h v)) = Lstar := by
    simp only [titsStar_tripPolyL, map_add, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]; dsimp only [Lstar]; ring
  rw [tripPolyA_def, tripPolyB_def, tripPolyC_def]
  simp only [map_add, map_mul, map_pow, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hevL, hevLstar]; dsimp only [L, Lstar] at huQ' ⊢
  calc _ = _ - ((u * uσ + v 0) * (u ^ 2 * uσ + titsAutomorphism h (v 0)) *
              (1 + t + titsAutomorphism h t + u * v 3) +
            u * (u ^ 2 + titsAutomorphism h (v 1)) * (uσ + v 1) ^ 2 +
            u * (u ^ 2 * uσ + titsAutomorphism h (v 0)) * (uσ + v 1) * (t + v 2) +
            u * (u * uσ + v 0) ^ 2 * (titsAutomorphism h t + titsAutomorphism h (v 2))) := by
          rw [huQ', sub_zero]
    _ = 0 := by ring_nf; simp [fq_two]

private lemma totalDegree_mul_le {R : Type*} [CommSemiring R] {P Q : MvPolynomial (Fin 2) R}
    {m n : ℕ} (hP : P.totalDegree ≤ m) (hQ : Q.totalDegree ≤ n) :
    (P * Q).totalDegree ≤ m + n := (MvPolynomial.totalDegree_mul P Q).trans (Nat.add_le_add hP hQ)

private lemma totalDegree_add_le {R : Type*} [CommSemiring R] {P Q : MvPolynomial (Fin 2) R}
    {m : ℕ} (hP : P.totalDegree ≤ m) (hQ : Q.totalDegree ≤ m) :
    (P + Q).totalDegree ≤ m := (MvPolynomial.totalDegree_add P Q).trans (max_le hP hQ)

private lemma totalDegree_sq_le {R : Type*} [CommSemiring R] {P : MvPolynomial (Fin 2) R}
    {m : ℕ} (hP : P.totalDegree ≤ m) : (P ^ 2).totalDegree ≤ 2 * m :=
  (MvPolynomial.totalDegree_pow P 2).trans (Nat.mul_le_mul_left 2 hP)

private lemma totalDegree_X_le (h : ℕ) (i : Fin 2) :
    (MvPolynomial.X i : Poly2 h).totalDegree ≤ 1 := by simp

private lemma totalDegree_C_le (h : ℕ) (c : Fq h) (m : ℕ) :
    (MvPolynomial.C c : Poly2 h).totalDegree ≤ m := by simp

private lemma totalDegree_C_mul_X_add_C_le (h : ℕ) (a b : Fq h) (i : Fin 2) :
    (MvPolynomial.C a * MvPolynomial.X i + MvPolynomial.C b : Poly2 h).totalDegree ≤ 1 :=
  totalDegree_add_le
    (totalDegree_mul_le (totalDegree_C_le h a 0) (totalDegree_X_le h i))
    (totalDegree_C_le h b 1)

/-- Total degree bound `deg(tripPolyL h v) ≤ 2`. -/
theorem totalDegree_tripPolyL_le (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    (tripPolyL h v).totalDegree ≤ 2 :=
  totalDegree_add_le (totalDegree_C_le h _ 2)
    (totalDegree_mul_le (totalDegree_X_le h 0) (totalDegree_X_le h 1))

/-- Total degree bound `deg(titsStar h (tripPolyL h v)) ≤ 3`. -/
theorem totalDegree_titsStar_tripPolyL_le (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    (titsStar h (tripPolyL h v)).totalDegree ≤ 3 := by
  rw [titsStar_tripPolyL]
  exact totalDegree_add_le (totalDegree_C_le h _ 3)
    (totalDegree_mul_le (totalDegree_sq_le (totalDegree_X_le h 0)) (totalDegree_X_le h 1))

/-- Total degree bound `deg(tripPolyA h v) ≤ 3`. -/
theorem totalDegree_tripPolyA_le (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    (tripPolyA h v).totalDegree ≤ 3 :=
  totalDegree_mul_le (totalDegree_C_mul_X_add_C_le h _ _ 0) (totalDegree_tripPolyL_le h v)

/-- Total degree bound `deg(tripPolyB h v) ≤ 4`. -/
theorem totalDegree_tripPolyB_le (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    (tripPolyB h v).totalDegree ≤ 4 := by
  rw [tripPolyB_def, add_comm (MvPolynomial.C (v 0))]
  exact totalDegree_mul_le (totalDegree_C_mul_X_add_C_le h _ _ 0)
    (totalDegree_titsStar_tripPolyL_le h v)

/-- Total degree bound `deg(tripPolyC h v) ≤ 6`. -/
theorem totalDegree_tripPolyC_le (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    (tripPolyC h v).totalDegree ≤ 6 := by
  rw [tripPolyC_def]
  have hL := totalDegree_tripPolyL_le h v; have hLs := totalDegree_titsStar_tripPolyL_le h v
  have hX1y := totalDegree_add_le (totalDegree_X_le h 1) (totalDegree_C_le h (v 1) 1)
  refine totalDegree_add_le (totalDegree_add_le (totalDegree_add_le ?_ ?_) ?_) ?_
  · have h1w : (1 + MvPolynomial.C (v 3) * MvPolynomial.X 0 : Poly2 h).totalDegree ≤ 1 := by
      rw [add_comm (1 : Poly2 h), ← MvPolynomial.C_1]; exact totalDegree_C_mul_X_add_C_le h _ _ 0
    exact totalDegree_mul_le (totalDegree_mul_le h1w hL) hLs
  · exact (totalDegree_mul_le
      (totalDegree_mul_le (totalDegree_X_le h 0)
        (totalDegree_add_le (totalDegree_sq_le (totalDegree_X_le h 0)) (totalDegree_C_le h _ 2)))
      (totalDegree_sq_le hX1y)).trans (by decide)
  · exact (totalDegree_mul_le
      (totalDegree_mul_le (totalDegree_mul_le (totalDegree_C_le h _ 0) (totalDegree_X_le h 0)) hX1y)
      hLs).trans (by decide)
  · exact (totalDegree_mul_le
      (totalDegree_mul_le (totalDegree_C_le h _ 0) (totalDegree_X_le h 0))
      (totalDegree_sq_le hL)).trans (by decide)

private def m2 (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b

@[simp]
private lemma m2_eq_iff {a₁ b₁ a₂ b₂ : ℕ} : m2 a₁ b₁ = m2 a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
  · simpa [m2] using DFunLike.congr_fun h 0
  · simpa [m2] using DFunLike.congr_fun h 1

private lemma monomial_m2 {R : Type*} [CommSemiring R] (a b : ℕ) (c : R) :
    MvPolynomial.monomial (m2 a b) c =
      MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [m2, mul_assoc]

private lemma coeff_monomial_m2 {R : Type*} [CommSemiring R] (a b a' b' : ℕ) (c : R) :
    (MvPolynomial.monomial (m2 a b) c).coeff (m2 a' b') =
      if a = a' ∧ b = b' then c else 0 := by
  rw [MvPolynomial.coeff_monomial]; simp only [m2_eq_iff]

private lemma xσ_mul_x (h : ℕ) (x : Fq h) : titsAutomorphism h x * x = x ^ (titsPow h + 1) := by
  rw [titsAutomorphism_apply, ← titsPow_def, pow_add, pow_one]

/-- Explicit expansion of `tripPolyA h v`. -/
theorem tripPolyA_eq (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    tripPolyA h v =
      MvPolynomial.C (v 0) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
      MvPolynomial.C (titsAutomorphism h (v 0)) * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C (v 0 ^ 2) * MvPolynomial.X 0 +
      MvPolynomial.C (v 0 ^ (titsPow h + 1)) := by
  rw [tripPolyA_def, tripPolyL_def, ← xσ_mul_x]; simp only [map_mul, map_pow]; ring

/-- Explicit expansion of `tripPolyB h v`. -/
theorem tripPolyB_eq (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    tripPolyB h v =
      MvPolynomial.C (v 1) * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 +
      MvPolynomial.C (v 0) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
      MvPolynomial.C (titsAutomorphism h (v 0) * v 1) * MvPolynomial.X 0 +
      MvPolynomial.C (v 0 ^ (titsPow h + 1)) := by
  rw [tripPolyB_def, titsStar_tripPolyL, ← xσ_mul_x]; simp only [map_mul]; ring

private lemma tripPolyC_eq_monomial (h : ℕ) (v : Vec4 h) :
    tripPolyC h v = MvPolynomial.monomial (m2 4 2) (v 3) +
      MvPolynomial.monomial (m2 3 2) (v 2 + titsAutomorphism h (v 2)) +
      MvPolynomial.monomial (m2 3 1) (v 3 * v 0 + v 1 * v 2) +
      MvPolynomial.monomial (m2 3 0) (v 1 ^ 2) +
      MvPolynomial.monomial (m2 2 1) (v 0 + v 3 * titsAutomorphism h (v 0)) +
      MvPolynomial.monomial (m2 1 2) (titsAutomorphism h (v 1)) +
      MvPolynomial.monomial (m2 1 1) (titsAutomorphism h (v 0) * (1 + v 2)) +
      MvPolynomial.monomial (m2 1 0) (suzukiTitsQuadForm h v) +
      MvPolynomial.monomial (m2 0 0) (v 0 ^ (titsPow h + 1)) := by
  rw [tripPolyC_def, titsStar_tripPolyL, tripPolyL_def]
  simp only [monomial_m2, pow_zero, pow_one, mul_one, suzukiTitsQuadForm_def]
  rw [← xσ_mul_x h (v 0), show v 1 ^ (titsPow h + 2) = titsAutomorphism h (v 1) * v 1 ^ 2 from by
    rw [titsAutomorphism_apply, ← titsPow_def, ← pow_add]]
  simp only [map_add, map_mul, map_pow, map_one]
  ring_nf
  simp only [poly_two, mul_zero, add_zero]

/-- Coefficient of `X₀^4 * X₁^2` in `tripPolyC h v` is `v 3`. -/
theorem coeff_tripPolyC_4_2 (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    (tripPolyC h v).coeff (Finsupp.single 0 4 + Finsupp.single 1 2) = v 3 := by
  change (tripPolyC h v).coeff (m2 4 2) = v 3; rw [tripPolyC_eq_monomial]; simp

/-- Coefficient of `X₀^3 * X₁` in `tripPolyC h v` is `v 3 * v 0 + v 1 * v 2`. -/
theorem coeff_tripPolyC_3_1 (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    (tripPolyC h v).coeff (Finsupp.single 0 3 + Finsupp.single 1 1) = v 3 * v 0 + v 1 * v 2 := by
  change (tripPolyC h v).coeff (m2 3 1) = v 3 * v 0 + v 1 * v 2; rw [tripPolyC_eq_monomial]; simp

/-- Coefficient of `X₀^3` in `tripPolyC h v` is `v 1 ^ 2`. -/
theorem coeff_tripPolyC_3_0 (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    (tripPolyC h v).coeff (Finsupp.single 0 3) = v 1 ^ 2 := by
  rw [show (Finsupp.single (0 : Fin 2) 3) = m2 3 0 from by simp [m2], tripPolyC_eq_monomial]; simp

/-- Coefficient of `X₀ * X₁` in `tripPolyC h v` is `σ(v 0) * (1 + v 2)`. -/
theorem coeff_tripPolyC_1_1 (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    (tripPolyC h v).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) =
      titsAutomorphism h (v 0) * (1 + v 2) := by
  change (tripPolyC h v).coeff (m2 1 1) = titsAutomorphism h (v 0) * (1 + v 2)
  rw [tripPolyC_eq_monomial]; simp

/-- Constant coefficient of `tripPolyC h v` is `v 0 ^ (titsPow h + 1)`. -/
theorem coeff_tripPolyC_0_0 (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    (tripPolyC h v).coeff 0 = v 0 ^ (titsPow h + 1) := by
  rw [show (0 : Fin 2 →₀ ℕ) = m2 0 0 from by simp [m2], tripPolyC_eq_monomial]; simp

/-- Evaluation of `tripPolyA h v` at `(0, 0)` equals `v 0 ^ (titsPow h + 1)`. -/
@[simp]
theorem eval_zero_tripPolyA (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    MvPolynomial.eval ![0, 0] (tripPolyA h v) = v 0 ^ (titsPow h + 1) := by
  rw [tripPolyA_eq]; simp

/-- Evaluation of `tripPolyB h v` at `(0, 0)` equals `v 0 ^ (titsPow h + 1)`. -/
@[simp]
theorem eval_zero_tripPolyB (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    MvPolynomial.eval ![0, 0] (tripPolyB h v) = v 0 ^ (titsPow h + 1) := by
  rw [tripPolyB_eq]; simp

/-- Evaluation of `tripPolyC h v` at `(0, 0)` equals `v 0 ^ (titsPow h + 1)`. -/
@[simp]
theorem eval_zero_tripPolyC (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    MvPolynomial.eval ![0, 0] (tripPolyC h v) = v 0 ^ (titsPow h + 1) := by
  rw [tripPolyC_def, tripPolyL_def]
  simp only [map_add, map_mul, map_pow, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, titsStar_C, titsStar_X_zero, titsStar_X_one,
    mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
  rw [one_mul, mul_comm (v 0), xσ_mul_x]

end

end Papers.arxiv_2609_35361
