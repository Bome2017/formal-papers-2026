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

public import Papers.arxiv_2609_35361.SuzukiTitsQuadForm

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Finset.Card

/-!
# Common Neighborhoods of Triples and Quadruples in `ST_q`

This module completes the common-neighborhood analysis of the Suzuki--Tits graph
`suzukiTitsGraph h` over `𝔽_q` (`q = 2 ^ (2 * h + 1)`), re-exporting `SuzukiTitsQuadForm` and
proving parts `(f)` and `(g)` of `lem:suzukitits`:

1. **Triple common-neighbor bounds and part `(f)`**: `inPlane34`, bounds on `s` inside
   `Π = span {e3, e4}` and on `t` outside `Π`, and `< 2 * q` common neighbors for every triple
   of pairwise distinct vertices (`natCard_commonNeighbors_triple_lt`,
   `card_commonNeighbors_triple_lt`).
2. **Quadruple common-neighbor bound and part `(g)`**: polynomial elimination showing that outside
   an exceptional set `S` of size `q ^ 2 - 2 < q ^ 2`, any quadruple of pairwise distinct vertices
   has at most `2500` common neighbors (`exists_finset_card_lt_sq_natCard_commonNeighbors_quad_le`,
   `exists_finset_card_lt_sq_commonNeighbors_quad_le`).
3. **Bundled `lem:suzukitits` summary and non-vacuity at `h = 1`**: `suzukiTitsGraph_properties`
   and `nonvacuity_suzukiTitsNeighborhoods_h1`.

## Main declarations

- `Papers.arxiv_2609_35361.inPlane34`, `Papers.arxiv_2609_35361.inPlane34_def`.
- `Papers.arxiv_2609_35361.natCard_s_of_mem_commonNeighbors_zero_e3_of_inPlane`,
  `Papers.arxiv_2609_35361.card_s_of_mem_commonNeighbors_zero_e3_of_inPlane`,
  `Papers.arxiv_2609_35361.natCard_t_of_mem_commonNeighbors_zero_e3_of_not_inPlane`,
  `Papers.arxiv_2609_35361.card_t_of_mem_commonNeighbors_zero_e3_of_not_inPlane`.
- `Papers.arxiv_2609_35361.natCard_commonNeighbors_triple_lt`,
  `Papers.arxiv_2609_35361.card_commonNeighbors_triple_lt`.
- `Papers.arxiv_2609_35361.exists_finset_card_lt_sq_natCard_commonNeighbors_quad_le`,
  `Papers.arxiv_2609_35361.exists_finset_card_lt_sq_commonNeighbors_quad_le`.
- `Papers.arxiv_2609_35361.suzukiTitsGraph_properties`,
  `Papers.arxiv_2609_35361.nonvacuity_suzukiTitsNeighborhoods_h1`.

## Source correspondence

- `main.tex`, Section 2 and Appendix A
  (`\label{app:Suzuki-Tits}`, proofs of parts `(f)` and `(g)`).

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

private lemma poly_add_self (h : ℕ) (P : Poly2 h) : P + P = 0 := by
  rw [← two_mul, poly_two, zero_mul]

private lemma poly_add_eq_zero {h : ℕ} {P Q : Poly2 h} : P + Q = 0 ↔ P = Q := by
  refine ⟨fun hPQ ↦ ?_, fun hPQ ↦ hPQ ▸ poly_add_self h Q⟩
  calc P = P + 0 := (add_zero P).symm
    _ = P + (Q + Q) := by rw [poly_add_self]
    _ = (P + Q) + Q := (add_assoc P Q Q).symm
    _ = Q := by rw [hPQ, zero_add]

private lemma adj_iff_adj_zero_add (h : ℕ) (x y : Vec4 h) :
    (suzukiTitsGraph h).Adj x y ↔ (suzukiTitsGraph h).Adj 0 (x + y) := by
  simp only [suzukiTitsGraph_adj_iff, zero_add]

private def commonNeighborsPredEquiv {V : Type*} {G : SimpleGraph V}
    (φ : G ≃g G) {x y x₀ y₀ : V} (hx : φ x = x₀) (hy : φ y = y₀) (P : V → Prop) :
    {w : V // w ∈ G.commonNeighbors x y ∧ P w} ≃
      {w : V // w ∈ G.commonNeighbors x₀ y₀ ∧ P (φ.symm w)} where
  toFun := fun ⟨w, hw, hP⟩ ↦ ⟨φ w,
    ⟨hx ▸ φ.map_rel_iff.mpr hw.1, hy ▸ φ.map_rel_iff.mpr hw.2⟩, by rwa [φ.symm_apply_apply]⟩
  invFun := fun ⟨w, hw, hP⟩ ↦ ⟨φ.symm w,
    ⟨by have h1 := φ.symm.map_rel_iff.mpr hw.1; rwa [φ.symm_apply_eq.mpr hx.symm] at h1,
     by have h2 := φ.symm.map_rel_iff.mpr hw.2; rwa [φ.symm_apply_eq.mpr hy.symm] at h2⟩, hP⟩
  left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (φ.symm_apply_apply w)
  right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (φ.apply_symm_apply w)

private lemma eq_e4_of_mem_directions_zero (h : ℕ) {d : Vec4 h}
    (hd : d ∈ suzukiTitsDirections h) (hd0 : d 0 = 0) : d = vec4 0 0 0 1 := by
  rcases (mem_suzukiTitsDirections_iff h d).mp hd with rfl | ⟨a, b, rfl⟩
  · rfl
  · simp at hd0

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

private lemma monomial_m2_mul {R : Type*} [CommSemiring R] (a₁ b₁ a₂ b₂ : ℕ) (c₁ c₂ : R) :
    MvPolynomial.monomial (m2 a₁ b₁) c₁ * MvPolynomial.monomial (m2 a₂ b₂) c₂ =
      MvPolynomial.monomial (m2 (a₁ + a₂) (b₁ + b₂)) (c₁ * c₂) := by
  rw [MvPolynomial.monomial_mul_monomial]; congr 1
  simp only [m2, Finsupp.single_add]; abel_nf

private lemma titsStar_tripPolyL (h : ℕ) (v : Vec4 h) :
    titsStar h (tripPolyL h v) =
      MvPolynomial.C (titsAutomorphism h (v 0)) + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 := by
  rw [tripPolyL_def, map_add, map_mul, titsStar_C, titsStar_X_zero, titsStar_X_one,
    mul_comm (MvPolynomial.X 1)]

private lemma tripPolyA_eq_monomial (h : ℕ) (v : Vec4 h) :
    tripPolyA h v = MvPolynomial.monomial (m2 2 1) (v 0) +
      MvPolynomial.monomial (m2 1 1) (titsAutomorphism h (v 0)) +
      MvPolynomial.monomial (m2 1 0) (v 0 ^ 2) +
      MvPolynomial.monomial (m2 0 0) (v 0 ^ (titsPow h + 1)) := by
  rw [tripPolyA_eq]; simp only [monomial_m2, pow_one, pow_zero, mul_one]

private lemma tripPolyB_eq_monomial (h : ℕ) (v : Vec4 h) :
    tripPolyB h v = MvPolynomial.monomial (m2 3 1) (v 1) +
      MvPolynomial.monomial (m2 2 1) (v 0) +
      MvPolynomial.monomial (m2 1 0) (titsAutomorphism h (v 0) * v 1) +
      MvPolynomial.monomial (m2 0 0) (v 0 ^ (titsPow h + 1)) := by
  rw [tripPolyB_eq]; simp only [monomial_m2, pow_one, pow_zero, mul_one]

/-! ### 1. Plane `Π` and triple common-neighbor bound `(f)` -/

/-- Predicate expressing that `v` lies in the plane `Π = span {e3, e4}`, i.e., `v 0 = 0` and
`v 1 = 0`. -/
def inPlane34 {α : Type*} [Zero α] (v : Fin 4 → α) : Prop := v 0 = 0 ∧ v 1 = 0

/-- Definitional unfolding of `inPlane34`. -/
theorem inPlane34_def {α : Type*} [Zero α] (v : Fin 4 → α) :
    inPlane34 v ↔ v 0 = 0 ∧ v 1 = 0 := Iff.rfl

private lemma s_eq_of_mem_commonNeighbors_zero_e3_of_inPlane (h : ℕ)
    {v : Vec4 h} (hv0 : v ≠ 0) (hve3 : v ≠ e3) (hvP : inPlane34 v)
    {s : (Fq h)ˣ} {t : Fq h}
    (hmem : commonNeighborParam h s t ∈
      (suzukiTitsGraph h).commonNeighbors 0 e3 ∩ (suzukiTitsGraph h).neighborSet v) :
    (s : Fq h) = (v 2 + titsAutomorphism h (v 2)) / v 3 := by
  have heq := trip_commonNeighbor_equation h s t v hmem.2.symm
  rcases hvP with ⟨hx0, hy0⟩
  set u : Fq h := (s : Fq h); set uσ := titsAutomorphism h u
  have hevA : MvPolynomial.eval ![u, uσ] (tripPolyA h v) = 0 := by simp [tripPolyA_def, hx0]
  have hevB : MvPolynomial.eval ![u, uσ] (tripPolyB h v) = 0 := by simp [tripPolyB_def, hx0, hy0]
  have hevC : MvPolynomial.eval ![u, uσ] (tripPolyC h v) =
      u ^ (2 * titsPow h + 3) * (v 3 * u + v 2 + titsAutomorphism h (v 2)) := by
    rw [tripPolyC_def, tripPolyL_def]
    simp only [hx0, hy0, map_zero, add_zero, zero_add, map_add, map_mul, map_pow,
      map_one, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, titsStar_X_zero, titsStar_X_one]
    rw [show uσ = u ^ titsPow h from titsAutomorphism_apply h u]; ring_nf; simp [fq_two]
  rw [hevA, hevB, hevC, zero_mul, zero_mul, zero_add, zero_add] at heq
  have hlin : v 3 * u + v 2 + titsAutomorphism h (v 2) = 0 :=
    (mul_eq_zero.mp heq).resolve_left (pow_ne_zero _ s.ne_zero)
  have hw0 : v 3 ≠ 0 := by
    intro hw; rw [hw, zero_mul, zero_add] at hlin
    have hσz : titsAutomorphism h (v 2) = v 2 := (CharTwo.add_eq_zero.mp hlin).symm
    by_cases hz : v 2 = 0
    · exact hv0 (by rw [eq_vec4 v, hx0, hy0, hz, hw]; simp)
    · have hmul : v 2 ^ (2 ^ (h + 1) - 1) * v 2 = 1 * v 2 := by
        rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, ← titsAutomorphism_apply,
          hσz, one_mul]
      exact hve3 (by
        rw [eq_vec4 v, hx0, hy0, (pow_titsSubOne_eq_one_iff h).mp (mul_right_cancel₀ hz hmul), hw]
        rfl)
  exact eq_div_of_mul_eq hw0 (by
    rw [mul_comm, ← CharTwo.add_eq_zero, ← add_assoc]; exact hlin)

/-- If `v ≠ 0` and `v ≠ e3` lies in `Π`, there is at most one `s : (𝔽_q)ˣ` such that
`commonNeighborParam h s t` is a common neighbor of `0, e3, v` for some `t` (`Nat.card` form). -/
theorem natCard_s_of_mem_commonNeighbors_zero_e3_of_inPlane (h : ℕ)
    {v : Fin 4 → GaloisField 2 (2 * h + 1)} (hv0 : v ≠ 0) (hve3 : v ≠ e3) (hvP : inPlane34 v) :
    Nat.card {s : (GaloisField 2 (2 * h + 1))ˣ //
      ∃ t : GaloisField 2 (2 * h + 1),
        commonNeighborParam h s t ∈
          (suzukiTitsGraph h).commonNeighbors 0 e3 ∩ (suzukiTitsGraph h).neighborSet v} ≤ 1 := by
  let f : {s : (Fq h)ˣ // ∃ t : Fq h, commonNeighborParam h s t ∈
      (suzukiTitsGraph h).commonNeighbors 0 e3 ∩ (suzukiTitsGraph h).neighborSet v} → Unit :=
    fun _ ↦ ()
  have hf : Function.Injective f := by
    rintro ⟨s₁, t₁, h1⟩ ⟨s₂, t₂, h2⟩ _
    refine Subtype.ext (Units.ext ?_)
    rw [s_eq_of_mem_commonNeighbors_zero_e3_of_inPlane h hv0 hve3 hvP h1,
      s_eq_of_mem_commonNeighbors_zero_e3_of_inPlane h hv0 hve3 hvP h2]
  exact (Nat.card_le_card_of_injective f hf).trans_eq Nat.card_unique

/-- If `v ∉ {0, e3}` lies in `Π`, there is at most one `s : (𝔽_q)ˣ` such that
`commonNeighborParam h s t` is a common neighbor of `0, e3, v` for some `t`. -/
theorem card_s_of_mem_commonNeighbors_zero_e3_of_inPlane (h : ℕ)
    {v : Fin 4 → GaloisField 2 (2 * h + 1)}
    [DecidableEq (Fin 4 → GaloisField 2 (2 * h + 1))]
    (hv : v ∉ ({0, e3} : Finset (Fin 4 → GaloisField 2 (2 * h + 1))))
    (hvP : inPlane34 v)
    [Fintype (GaloisField 2 (2 * h + 1))]
    [DecidableEq (GaloisField 2 (2 * h + 1))]
    [DecidablePred fun s : (GaloisField 2 (2 * h + 1))ˣ ↦
      ∃ t : GaloisField 2 (2 * h + 1),
        commonNeighborParam h s t ∈
          (suzukiTitsGraph h).commonNeighbors 0 e3 ∩ (suzukiTitsGraph h).neighborSet v] :
    (Finset.univ.filter fun s : (GaloisField 2 (2 * h + 1))ˣ ↦
      ∃ t : GaloisField 2 (2 * h + 1),
        commonNeighborParam h s t ∈ (suzukiTitsGraph h).commonNeighbors 0 e3 ∩
          (suzukiTitsGraph h).neighborSet v).card ≤ 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
  exact natCard_s_of_mem_commonNeighbors_zero_e3_of_inPlane h hv.1 hv.2 hvP

/-- If `v ∉ Π`, then for every `s : (𝔽_q)ˣ`, there are at most two `t : 𝔽_q` such that
`commonNeighborParam h s t` is a common neighbor of `0, e3, v` (`Nat.card` form). -/
theorem natCard_t_of_mem_commonNeighbors_zero_e3_of_not_inPlane (h : ℕ)
    {v : Fin 4 → GaloisField 2 (2 * h + 1)} (hvP : ¬ inPlane34 v)
    (s : (GaloisField 2 (2 * h + 1))ˣ) :
    Nat.card {t : GaloisField 2 (2 * h + 1) //
      commonNeighborParam h s t ∈
        (suzukiTitsGraph h).commonNeighbors 0 e3 ∩ (suzukiTitsGraph h).neighborSet v} ≤ 2 := by
  set u : Fq h := (s : Fq h); have hu : u ≠ 0 := s.ne_zero
  by_cases hux : u ^ (titsPow h + 1) = v 0
  · have ht_eq : ∀ t : Fq h, commonNeighborParam h s t ∈
        (suzukiTitsGraph h).commonNeighbors 0 e3 ∩ (suzukiTitsGraph h).neighborSet v → t = v 2 := by
      intro t ht
      have hadj0 : (suzukiTitsGraph h).Adj 0 (commonNeighborParam h s t + v) :=
        (adj_iff_adj_zero_add h _ _).mp ht.2.symm
      rw [suzukiTitsGraph_adj_iff] at hadj0
      rcases hadj0 with ⟨c, d, hd, hsum⟩; rw [zero_add] at hsum
      have hd_eq : d = vec4 0 0 0 1 := eq_e4_of_mem_directions_zero h hd (by
        have h0' := congrFun hsum 0
        rw [Pi.add_apply, commonNeighborParam_def, vec4_zero, hux, CharTwo.add_self_eq_zero,
          Pi.smul_apply, smul_eq_mul] at h0'
        exact (mul_eq_zero.mp h0'.symm).resolve_left c.ne_zero)
      have h2' := congrFun hsum 2
      rw [Pi.add_apply, commonNeighborParam_def, vec4_two, hd_eq, Pi.smul_apply, vec4_two,
        smul_eq_mul, mul_zero] at h2'
      exact CharTwo.add_eq_zero.mp h2'
    let f : {t : Fq h // commonNeighborParam h s t ∈
        (suzukiTitsGraph h).commonNeighbors 0 e3 ∩ (suzukiTitsGraph h).neighborSet v} → Unit :=
      fun _ ↦ ()
    have hf : Function.Injective f :=
      fun ⟨t₁, h1⟩ ⟨t₂, h2⟩ _ ↦ Subtype.ext ((ht_eq t₁ h1).trans (ht_eq t₂ h2).symm)
    exact ((Nat.card_le_card_of_injective f hf).trans_eq Nat.card_unique).trans (by decide)
  · set a := MvPolynomial.eval ![u, titsAutomorphism h u] (tripPolyA h v)
    set b := MvPolynomial.eval ![u, titsAutomorphism h u] (tripPolyB h v)
    set c := MvPolynomial.eval ![u, titsAutomorphism h u] (tripPolyC h v)
    let F : Poly2 h := MvPolynomial.C a * MvPolynomial.X 1 +
      MvPolynomial.C b * MvPolynomial.X 0 + MvPolynomial.C c
    have hF0 : F ≠ 0 := by
      intro hF
      have hc0 : c = 0 := by simpa [F] using congrArg (MvPolynomial.eval ![0, 0]) hF
      have ha0 : a = 0 := by simpa [F, hc0] using congrArg (MvPolynomial.eval ![0, 1]) hF
      have hb0 : b = 0 := by simpa [F, hc0] using congrArg (MvPolynomial.eval ![1, 0]) hF
      have hL0 : v 0 + u * titsAutomorphism h u ≠ 0 := fun hL ↦ hux (by
        rw [titsAutomorphism_apply, ← titsPow_def, ← pow_succ'] at hL
        exact (CharTwo.add_eq_zero.mp hL).symm)
      by_cases hx : v 0 = 0
      · have hy : v 1 ≠ 0 := fun hy0 ↦ hvP ⟨hx, hy0⟩
        have hb_val : b = v 1 * u ^ 3 * titsAutomorphism h u := by
          dsimp only [b]; rw [tripPolyB_def, titsStar_tripPolyL]
          simp only [hx, map_zero, zero_add, map_mul, map_pow, MvPolynomial.eval_C,
            MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        have huσ : titsAutomorphism h u ≠ 0 :=
          (map_ne_zero_iff (titsAutomorphism h) (titsAutomorphism_injective h)).mpr hu
        exact mul_ne_zero (mul_ne_zero hy (pow_ne_zero 3 hu)) huσ (hb_val ▸ hb0)
      · have ha_val : a = (v 0 * u + titsAutomorphism h (v 0)) *
            (v 0 + u * titsAutomorphism h u) := by
          dsimp only [a]; rw [tripPolyA_def, tripPolyL_def]
          simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one]
        have hlin : v 0 * u + titsAutomorphism h (v 0) = 0 :=
          (mul_eq_zero.mp (ha_val ▸ ha0)).resolve_right hL0
        have hu_eq : u = v 0 ^ (2 ^ (h + 1) - 1) := mul_left_cancel₀ hx (by
          rw [mul_comm (v 0) u, ← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow,
            ← titsAutomorphism_apply, ← CharTwo.add_eq_zero.mp hlin, mul_comm])
        apply hux; rw [hu_eq, titsPow_def]; exact pow_titsSubOne_titsAddOne h (v 0)
    have hdeg : F.totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans (max_le
          ((MvPolynomial.totalDegree_mul _ _).trans (by simp))
          ((MvPolynomial.totalDegree_mul _ _).trans (by simp))))
        (by simp))
    let incl : {t : Fq h // commonNeighborParam h s t ∈
        (suzukiTitsGraph h).commonNeighbors 0 e3 ∩ (suzukiTitsGraph h).neighborSet v} →
        {t : Fq h // MvPolynomial.eval ![t, titsAutomorphism h t] F = 0} :=
      fun x ↦ ⟨x.1, by simpa [F, a, b, c, mul_assoc] using
        trip_commonNeighbor_equation h s x.1 v x.2.2.symm⟩
    have hincl : Function.Injective incl := fun _ _ h12 ↦
      Subtype.ext (congrArg (fun z : {t : Fq h //
        MvPolynomial.eval ![t, titsAutomorphism h t] F = 0} ↦ z.1) h12)
    simpa using (Nat.card_le_card_of_injective incl hincl).trans
      (natCard_roots_tits_pair_le h hF0 hdeg)

/-- If `v ∉ Π`, then for every `s : (𝔽_q)ˣ`, there are at most two `t : 𝔽_q` such that
`commonNeighborParam h s t` is a common neighbor of `0, e3, v`. -/
theorem card_t_of_mem_commonNeighbors_zero_e3_of_not_inPlane (h : ℕ)
    {v : Fin 4 → GaloisField 2 (2 * h + 1)} (hvP : ¬ inPlane34 v)
    (s : (GaloisField 2 (2 * h + 1))ˣ)
    [Fintype (GaloisField 2 (2 * h + 1))]
    [DecidablePred fun t : GaloisField 2 (2 * h + 1) ↦
      commonNeighborParam h s t ∈
        (suzukiTitsGraph h).commonNeighbors 0 e3 ∩ (suzukiTitsGraph h).neighborSet v] :
    (Finset.univ.filter fun t : GaloisField 2 (2 * h + 1) ↦
      commonNeighborParam h s t ∈
        (suzukiTitsGraph h).commonNeighbors 0 e3 ∩ (suzukiTitsGraph h).neighborSet v).card ≤ 2 := by
  rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
  exact natCard_t_of_mem_commonNeighbors_zero_e3_of_not_inPlane h hvP s

private def witnessST (h : ℕ) {w : Vec4 h}
    (hw : w ∈ (suzukiTitsGraph h).commonNeighbors 0 e3) :
    Σ s : (Fq h)ˣ, {t : Fq h // commonNeighborParam h s t = w} :=
  let s := Classical.choose ((mem_commonNeighbors_zero_e3_iff h w).mp hw)
  let ht := Classical.choose_spec ((mem_commonNeighbors_zero_e3_iff h w).mp hw)
  ⟨s, Classical.choose ht, Classical.choose_spec ht⟩

private lemma natCard_commonNeighbors_zero_e3_sub_le (h : ℕ)
    (P : Vec4 h → Prop) (S_s : Finset (Fq h)ˣ) (k : ℕ)
    (hS : ∀ s : (Fq h)ˣ, ∀ t : Fq h,
      commonNeighborParam h s t ∈ (suzukiTitsGraph h).commonNeighbors 0 e3 →
      P (commonNeighborParam h s t) → s ∈ S_s)
    (hT : ∀ s ∈ S_s, Nat.card {t : Fq h //
      commonNeighborParam h s t ∈ (suzukiTitsGraph h).commonNeighbors 0 e3 ∧
      P (commonNeighborParam h s t)} ≤ k) :
    Nat.card {w : Vec4 h //
      w ∈ (suzukiTitsGraph h).commonNeighbors 0 e3 ∧ P w} ≤ S_s.card * k := by
  let f : {w : Vec4 h // w ∈ (suzukiTitsGraph h).commonNeighbors 0 e3 ∧ P w} →
      Σ s : S_s, {t : Fq h //
        commonNeighborParam h s.1 t ∈ (suzukiTitsGraph h).commonNeighbors 0 e3 ∧
        P (commonNeighborParam h s.1 t)} := fun ⟨w, hw0, hwP⟩ ↦
    ⟨⟨(witnessST h hw0).1,
        hS _ _ ((witnessST h hw0).2.2.symm ▸ hw0) ((witnessST h hw0).2.2.symm ▸ hwP)⟩,
     ⟨(witnessST h hw0).2.1,
        (witnessST h hw0).2.2.symm ▸ hw0, (witnessST h hw0).2.2.symm ▸ hwP⟩⟩
  have hinj : Function.Injective f := by
    rintro ⟨w₁, hw0₁, hwP₁⟩ ⟨w₂, hw0₂, hwP₂⟩ h12
    dsimp only [f] at h12
    generalize witnessST h hw0₁ = p₁ at h12
    generalize witnessST h hw0₂ = p₂ at h12
    rcases p₁ with ⟨s₁, t₁, hst₁⟩
    rcases p₂ with ⟨s₂, t₂, hst₂⟩
    obtain ⟨hs_sub, hsnd⟩ := Sigma.ext_iff.mp h12
    have hs_eq : s₁ = s₂ := Subtype.ext_iff.mp hs_sub
    subst hs_eq
    have ht_eq : t₁ = t₂ := Subtype.ext_iff.mp (eq_of_heq hsnd)
    subst ht_eq
    exact Subtype.ext (hst₁.symm.trans hst₂)
  calc Nat.card {w : Vec4 h // w ∈ (suzukiTitsGraph h).commonNeighbors 0 e3 ∧ P w}
      ≤ Nat.card (Σ s : S_s, {t : Fq h //
          commonNeighborParam h s.1 t ∈ (suzukiTitsGraph h).commonNeighbors 0 e3 ∧
          P (commonNeighborParam h s.1 t)}) := Nat.card_le_card_of_injective f hinj
    _ = ∑ s : S_s, Nat.card {t : Fq h //
          commonNeighborParam h s.1 t ∈ (suzukiTitsGraph h).commonNeighbors 0 e3 ∧
          P (commonNeighborParam h s.1 t)} := Nat.card_sigma
    _ ≤ ∑ _s : S_s, k := Finset.sum_le_sum fun s _ ↦ hT s.1 s.2
    _ = S_s.card * k := by simp

private lemma natCard_commonNeighbors_zero_e3_inter_neighborSet_lt (h : ℕ)
    {v : Vec4 h} (hv0 : v ≠ 0) (hve3 : v ≠ e3) :
    Nat.card {w : Vec4 h //
      w ∈ (suzukiTitsGraph h).commonNeighbors 0 e3 ∧ (suzukiTitsGraph h).Adj v w} <
      2 * 2 ^ (2 * h + 1) := by
  classical
  let _ : Fintype (Fq h) := Fintype.ofFinite _
  let _ : DecidableEq (Fq h) := Classical.decEq _
  have hFq : Fintype.card (Fq h) = 2 ^ (2 * h + 1) :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 (2 * h + 1) (by omega))
  have hFqu : Fintype.card (Fq h)ˣ = 2 ^ (2 * h + 1) - 1 := by rw [Fintype.card_units, hFq]
  have hq_pos : 0 < 2 ^ (2 * h + 1) := Nat.two_pow_pos _
  by_cases hvP : inPlane34 v
  · let S_s := Finset.univ.filter fun s : (Fq h)ˣ ↦
      ∃ t : Fq h, commonNeighborParam h s t ∈
        (suzukiTitsGraph h).commonNeighbors 0 e3 ∩ (suzukiTitsGraph h).neighborSet v
    have hS_s : S_s.card ≤ 1 := by
      rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
      exact natCard_s_of_mem_commonNeighbors_zero_e3_of_inPlane h hv0 hve3 hvP
    have hle := natCard_commonNeighbors_zero_e3_sub_le h
      (fun w ↦ (suzukiTitsGraph h).Adj v w) S_s (2 ^ (2 * h + 1))
      (fun s t hw0 hwv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, hw0, hwv⟩)
      (fun s _ ↦ by
        let incl : {t : Fq h //
            commonNeighborParam h s t ∈ (suzukiTitsGraph h).commonNeighbors 0 e3 ∧
            (suzukiTitsGraph h).Adj v (commonNeighborParam h s t)} → Fq h := fun x ↦ x.1
        simpa [Nat.card_eq_fintype_card, hFq] using
          Fintype.card_le_of_injective incl
            (fun _ _ h12 ↦ Subtype.ext (congrArg (fun z : Fq h ↦ z) h12)))
    exact hle.trans_lt (by nlinarith)
  · have hle := natCard_commonNeighbors_zero_e3_sub_le h
      (fun w ↦ (suzukiTitsGraph h).Adj v w) (Finset.univ : Finset (Fq h)ˣ) 2
      (fun s _ _ _ ↦ Finset.mem_univ s)
      (fun s _ ↦ natCard_t_of_mem_commonNeighbors_zero_e3_of_not_inPlane h hvP s)
    rw [Finset.card_univ, hFqu] at hle; omega

/-- `Nat.card` of the common neighborhood of any three pairwise distinct vertices in
`suzukiTitsGraph h` is strictly less than `2 * 2 ^ (2 * h + 1)` (part `(f)`). -/
theorem natCard_commonNeighbors_triple_lt (h : ℕ)
    {x y z : Fin 4 → GaloisField 2 (2 * h + 1)}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Nat.card {w : Fin 4 → GaloisField 2 (2 * h + 1) //
      w ∈ (suzukiTitsGraph h).commonNeighbors x y ∧ (suzukiTitsGraph h).Adj z w} <
      2 * 2 ^ (2 * h + 1) := by
  by_cases hadj : (suzukiTitsGraph h).Adj x y
  · classical
    let _ : Fintype (Fq h) := Fintype.ofFinite _
    obtain ⟨C, _, hcn, hclq⟩ := isNClique_commonNeighbors_of_adj h hadj
    let incl : {w : Vec4 h //
        w ∈ (suzukiTitsGraph h).commonNeighbors x y ∧ (suzukiTitsGraph h).Adj z w} →
        (C \ {x, y} : Finset (Vec4 h)) :=
      fun w ↦ ⟨w.1, Finset.mem_coe.mp (hcn ▸ w.2.1)⟩
    have hincl : Function.Injective incl := fun _ _ h12 ↦
      Subtype.ext (congrArg (fun u : (C \ {x, y} : Finset (Vec4 h)) ↦ u.1) h12)
    have hsub_card : Nat.card (C \ {x, y} : Finset (Vec4 h)) = 2 ^ (2 * h + 1) - 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, hclq.card_eq]
    have hle : Nat.card {w : Vec4 h //
        w ∈ (suzukiTitsGraph h).commonNeighbors x y ∧ (suzukiTitsGraph h).Adj z w} ≤
        2 ^ (2 * h + 1) - 2 :=
      (Nat.card_le_card_of_injective incl hincl).trans_eq hsub_card
    exact (hle.trans (Nat.sub_le _ 2)).trans_lt (lt_two_mul_self (Nat.two_pow_pos _))
  · obtain ⟨φ, hφx, hφy⟩ := coArcTransitive_suzukiTitsGraph h hxy hadj
      e3_ne_zero.symm (not_adj_zero_e3 h)
    let v : Vec4 h := φ z
    have hv0 : v ≠ 0 := fun hv ↦ hxz (φ.injective (hv.trans hφx.symm)).symm
    have hve3 : v ≠ e3 := fun hv ↦ hyz (φ.injective (hv.trans hφy.symm)).symm
    let e := commonNeighborsPredEquiv φ hφx hφy (fun w ↦ (suzukiTitsGraph h).Adj z w)
    have heq : Nat.card {w : Vec4 h //
        w ∈ (suzukiTitsGraph h).commonNeighbors x y ∧ (suzukiTitsGraph h).Adj z w} =
        Nat.card {w : Vec4 h //
        w ∈ (suzukiTitsGraph h).commonNeighbors 0 e3 ∧ (suzukiTitsGraph h).Adj v w} := by
      rw [Nat.card_congr e]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ ?_)
      dsimp only [v]; rw [← φ.map_rel_iff, φ.apply_symm_apply]
    rw [heq]; exact natCard_commonNeighbors_zero_e3_inter_neighborSet_lt h hv0 hve3

/-- Cardinality of the common neighborhood of any three pairwise distinct vertices in
`suzukiTitsGraph h` is strictly less than `2 * 2 ^ (2 * h + 1)` (part `(f)`). -/
theorem card_commonNeighbors_triple_lt (h : ℕ)
    {x y z : Fin 4 → GaloisField 2 (2 * h + 1)}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    [Fintype (GaloisField 2 (2 * h + 1))]
    [DecidablePred fun w : Fin 4 → GaloisField 2 (2 * h + 1) ↦
      w ∈ (suzukiTitsGraph h).commonNeighbors x y ∧ (suzukiTitsGraph h).Adj z w] :
    (Finset.univ.filter fun w ↦
      w ∈ (suzukiTitsGraph h).commonNeighbors x y ∧ (suzukiTitsGraph h).Adj z w).card <
      2 * 2 ^ (2 * h + 1) := by
  rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
  exact natCard_commonNeighbors_triple_lt h hxy hxz hyz

/-! ### 2. Quadruple common-neighbor bound and part `(g)` -/

private def quadDelta (h : ℕ) (v₃ v₄ : Vec4 h) : Poly2 h :=
  tripPolyA h v₄ * tripPolyB h v₃ + tripPolyA h v₃ * tripPolyB h v₄

private def quadE (h : ℕ) (v₃ v₄ : Vec4 h) : Poly2 h :=
  tripPolyA h v₄ * tripPolyC h v₃ + tripPolyA h v₃ * tripPolyC h v₄

private def quadF (h : ℕ) (v₃ v₄ : Vec4 h) : Poly2 h :=
  tripPolyB h v₄ * tripPolyC h v₃ + tripPolyB h v₃ * tripPolyC h v₄

private def quadG (h : ℕ) (v₃ v₄ : Vec4 h) : Poly2 h :=
  titsStar h (quadE h v₃ v₄) * quadDelta h v₃ v₄ +
    quadF h v₃ v₄ * titsStar h (quadDelta h v₃ v₄)

private lemma totalDegree_quadDelta_le (h : ℕ) (v₃ v₄ : Vec4 h) :
    (quadDelta h v₃ v₄).totalDegree ≤ 7 :=
  (MvPolynomial.totalDegree_add _ _).trans (max_le
    ((MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_tripPolyA_le h v₄) (totalDegree_tripPolyB_le h v₃)))
    ((MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_tripPolyA_le h v₃) (totalDegree_tripPolyB_le h v₄))))

private lemma totalDegree_quadE_le (h : ℕ) (v₃ v₄ : Vec4 h) :
    (quadE h v₃ v₄).totalDegree ≤ 9 :=
  (MvPolynomial.totalDegree_add _ _).trans (max_le
    ((MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_tripPolyA_le h v₄) (totalDegree_tripPolyC_le h v₃)))
    ((MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_tripPolyA_le h v₃) (totalDegree_tripPolyC_le h v₄))))

private lemma totalDegree_quadF_le (h : ℕ) (v₃ v₄ : Vec4 h) :
    (quadF h v₃ v₄).totalDegree ≤ 10 :=
  (MvPolynomial.totalDegree_add _ _).trans (max_le
    ((MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_tripPolyB_le h v₄) (totalDegree_tripPolyC_le h v₃)))
    ((MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_tripPolyB_le h v₃) (totalDegree_tripPolyC_le h v₄))))

private lemma totalDegree_quadG_le (h : ℕ) (v₃ v₄ : Vec4 h) :
    (quadG h v₃ v₄).totalDegree ≤ 25 := by
  have h1 : (titsStar h (quadE h v₃ v₄)).totalDegree ≤ 18 :=
    (totalDegree_titsStar_le h _).trans (by have := totalDegree_quadE_le h v₃ v₄; omega)
  have h2 : (titsStar h (quadDelta h v₃ v₄)).totalDegree ≤ 14 :=
    (totalDegree_titsStar_le h _).trans (by have := totalDegree_quadDelta_le h v₃ v₄; omega)
  have hΔ := totalDegree_quadDelta_le h v₃ v₄; have hF := totalDegree_quadF_le h v₃ v₄
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le
    ((MvPolynomial.totalDegree_mul _ _).trans (by omega))
    ((MvPolynomial.totalDegree_mul _ _).trans (by omega)))

private lemma quad_elim_eq (h : ℕ) (P₁ P₂ Q₁ Q₂ R₁ R₂ t₁ t₂ : Fq h)
    (h1 : P₁ * t₁ + Q₁ * t₂ + R₁ = 0) (h2 : P₂ * t₁ + Q₂ * t₂ + R₂ = 0) :
    (P₂ * Q₁ + P₁ * Q₂) * t₂ = P₂ * R₁ + P₁ * R₂ := by
  have hcomb : (P₂ * Q₁ + P₁ * Q₂) * t₂ + (P₂ * R₁ + P₁ * R₂) =
      P₂ * (P₁ * t₁ + Q₁ * t₂ + R₁) + P₁ * (P₂ * t₁ + Q₂ * t₂ + R₂) := by
    ring_nf; simp [fq_two]
  rw [h1, h2, mul_zero, mul_zero, add_zero] at hcomb
  exact CharTwo.add_eq_zero.mp hcomb

private lemma quad_eval_relations (h : ℕ) (v₃ v₄ : Vec4 h) (s : (Fq h)ˣ) (t : Fq h)
    (h3 : (suzukiTitsGraph h).Adj (commonNeighborParam h s t) v₃)
    (h4 : (suzukiTitsGraph h).Adj (commonNeighborParam h s t) v₄) :
    MvPolynomial.eval ![(s : Fq h), titsAutomorphism h (s : Fq h)] (quadDelta h v₃ v₄) * t =
      MvPolynomial.eval ![(s : Fq h), titsAutomorphism h (s : Fq h)] (quadE h v₃ v₄) ∧
    MvPolynomial.eval ![(s : Fq h), titsAutomorphism h (s : Fq h)] (quadDelta h v₃ v₄) *
      titsAutomorphism h t =
      MvPolynomial.eval ![(s : Fq h), titsAutomorphism h (s : Fq h)] (quadF h v₃ v₄) := by
  let ev := MvPolynomial.eval ![(s : Fq h), titsAutomorphism h (s : Fq h)]
  have eq3 := trip_commonNeighbor_equation h s t v₃ h3
  have eq4 := trip_commonNeighbor_equation h s t v₄ h4
  refine ⟨?_, ?_⟩
  · change ev (tripPolyA h v₄ * tripPolyB h v₃ + tripPolyA h v₃ * tripPolyB h v₄) * t =
      ev (tripPolyA h v₄ * tripPolyC h v₃ + tripPolyA h v₃ * tripPolyC h v₄)
    simp only [map_add, map_mul]
    exact quad_elim_eq h _ _ _ _ _ _ (titsAutomorphism h t) t eq3 eq4
  · change ev (tripPolyA h v₄ * tripPolyB h v₃ + tripPolyA h v₃ * tripPolyB h v₄) *
      titsAutomorphism h t =
      ev (tripPolyB h v₄ * tripPolyC h v₃ + tripPolyB h v₃ * tripPolyC h v₄)
    simp only [map_add, map_mul]
    have hmul : (ev (tripPolyB h v₄) * ev (tripPolyA h v₃) +
          ev (tripPolyB h v₃) * ev (tripPolyA h v₄)) * titsAutomorphism h t =
        ev (tripPolyB h v₄) * ev (tripPolyC h v₃) +
          ev (tripPolyB h v₃) * ev (tripPolyC h v₄) := by
      have eq3' : ev (tripPolyB h v₃) * t + ev (tripPolyA h v₃) * titsAutomorphism h t +
          ev (tripPolyC h v₃) = 0 := by linear_combination eq3
      have eq4' : ev (tripPolyB h v₄) * t + ev (tripPolyA h v₄) * titsAutomorphism h t +
          ev (tripPolyC h v₄) = 0 := by linear_combination eq4
      exact quad_elim_eq h _ _ _ _ _ _ t (titsAutomorphism h t) eq3' eq4'
    linear_combination hmul

private lemma false_of_AB_eq_of_zero_ne (h : ℕ) {u₁ u₂ : Vec4 h}
    (hx1 : u₁ 0 ≠ 0) (hx2 : u₂ 0 = 0) (h2P : ¬ inPlane34 u₂)
    (hAB : tripPolyA h u₂ * tripPolyB h u₁ = tripPolyA h u₁ * tripPolyB h u₂) : False := by
  have hy2 : u₂ 1 ≠ 0 := fun hy ↦ h2P ⟨hx2, hy⟩
  have hA2 : tripPolyA h u₂ = 0 := by rw [tripPolyA_eq]; simp [hx2]
  have hB2 : tripPolyB h u₂ = MvPolynomial.monomial (m2 3 1) (u₂ 1) := by
    rw [tripPolyB_eq_monomial, hx2]; simp
  rw [hA2, zero_mul, zero_eq_mul] at hAB
  rcases hAB with hA1 | hB20
  · have hev := congrArg (MvPolynomial.eval ![0, 0]) hA1
    rw [eval_zero_tripPolyA, map_zero] at hev
    exact pow_ne_zero _ hx1 hev
  · rw [hB2, MvPolynomial.monomial_eq_zero] at hB20; exact hy2 hB20

private lemma quadF_ne_zero_of_quadDelta_eq_zero (h : ℕ) {v₃ v₄ : Vec4 h}
    (hne : v₃ ≠ v₄) (h3P : ¬ inPlane34 v₃) (h4P : ¬ inPlane34 v₄)
    (hΔ : quadDelta h v₃ v₄ = 0) : quadF h v₃ v₄ ≠ 0 := by
  intro hF
  have hAB : tripPolyA h v₄ * tripPolyB h v₃ = tripPolyA h v₃ * tripPolyB h v₄ :=
    poly_add_eq_zero.mp hΔ
  have hBC : tripPolyB h v₄ * tripPolyC h v₃ = tripPolyB h v₃ * tripPolyC h v₄ :=
    poly_add_eq_zero.mp hF
  by_cases hx3 : v₃ 0 = 0 <;> by_cases hx4 : v₄ 0 = 0
  · have hy3 : v₃ 1 ≠ 0 := fun hy ↦ h3P ⟨hx3, hy⟩
    have hy4 : v₄ 1 ≠ 0 := fun hy ↦ h4P ⟨hx4, hy⟩
    have hB3 : tripPolyB h v₃ = MvPolynomial.monomial (m2 3 1) (v₃ 1) := by
      rw [tripPolyB_eq_monomial, hx3]; simp
    have hB4 : tripPolyB h v₄ = MvPolynomial.monomial (m2 3 1) (v₄ 1) := by
      rw [tripPolyB_eq_monomial, hx4]; simp
    have hC_scal : MvPolynomial.C (v₄ 1) * tripPolyC h v₃ =
        MvPolynomial.C (v₃ 1) * tripPolyC h v₄ := by
      have hm : ∀ y : Fq h, MvPolynomial.monomial (m2 3 1) (1 : Fq h) * MvPolynomial.C y =
          MvPolynomial.monomial (m2 3 1) y := fun y ↦ by
        rw [show MvPolynomial.C y = MvPolynomial.monomial (m2 0 0) y from by simp [monomial_m2],
          monomial_m2_mul, one_mul, add_zero, add_zero]
      exact mul_left_cancel₀ (MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero) (by
        calc _ = (MvPolynomial.monomial (m2 3 1) (1 : Fq h) * MvPolynomial.C (v₄ 1)) *
                tripPolyC h v₃ := (mul_assoc _ _ _).symm
          _ = tripPolyB h v₄ * tripPolyC h v₃ := by rw [hm, ← hB4]
          _ = tripPolyB h v₃ * tripPolyC h v₄ := hBC
          _ = (MvPolynomial.monomial (m2 3 1) (1 : Fq h) * MvPolynomial.C (v₃ 1)) *
                tripPolyC h v₄ := by rw [hm, ← hB3]
          _ = _ := mul_assoc _ _ _)
    have hy_eq : v₃ 1 = v₄ 1 := by
      have hc30 := congrArg (fun P : Poly2 h ↦ P.coeff (Finsupp.single 0 3)) hC_scal
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        coeff_tripPolyC_3_0, coeff_tripPolyC_3_0] at hc30
      exact mul_left_cancel₀ (mul_ne_zero hy3 hy4) (by linear_combination hc30)
    have hCy3 : (MvPolynomial.C (v₃ 1) : Poly2 h) ≠ 0 := fun hC ↦
      hy3 (by simpa using congrArg (fun P : Poly2 h ↦ P.coeff 0) hC)
    have hC_eq : tripPolyC h v₃ = tripPolyC h v₄ :=
      mul_left_cancel₀ hCy3 (by rwa [← hy_eq] at hC_scal)
    have hw_eq : v₃ 3 = v₄ 3 := by
      have hc42 := congrArg (fun P : Poly2 h ↦
        P.coeff (Finsupp.single 0 4 + Finsupp.single 1 2)) hC_eq
      rwa [coeff_tripPolyC_4_2, coeff_tripPolyC_4_2] at hc42
    have hz_eq : v₃ 2 = v₄ 2 := by
      have hc31 := congrArg (fun P : Poly2 h ↦
        P.coeff (Finsupp.single 0 3 + Finsupp.single 1 1)) hC_eq
      rw [coeff_tripPolyC_3_1, coeff_tripPolyC_3_1, hx3, hx4, mul_zero, mul_zero,
        zero_add, zero_add, ← hy_eq] at hc31
      exact mul_left_cancel₀ hy3 hc31
    exact hne (by rw [eq_vec4 v₃, eq_vec4 v₄, hx3, hx4, hy_eq, hz_eq, hw_eq])
  · exact false_of_AB_eq_of_zero_ne h hx4 hx3 h3P hAB.symm
  · exact false_of_AB_eq_of_zero_ne h hx3 hx4 h4P hAB
  · have hc32 : ∀ u₁ u₂ : Vec4 h,
        (tripPolyA h u₁ * tripPolyB h u₂).coeff (m2 3 2) =
          titsAutomorphism h (u₁ 0) * u₂ 0 := fun u₁ u₂ ↦ by
      rw [tripPolyA_eq_monomial, tripPolyB_eq_monomial]
      simp only [add_mul, mul_add, monomial_m2_mul, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, coeff_monomial_m2]; simp
    have hx_eq : v₃ 0 = v₄ 0 := by
      have h32 := congrArg (fun P : Poly2 h ↦ P.coeff (m2 3 2)) hAB
      rw [hc32 v₄ v₃, hc32 v₃ v₄] at h32
      have hmul : (v₄ 0 * v₃ 0) * v₄ 0 ^ (2 ^ (h + 1) - 1) =
          (v₄ 0 * v₃ 0) * v₃ 0 ^ (2 ^ (h + 1) - 1) := by
        calc _ = (v₄ 0 ^ (2 ^ (h + 1) - 1) * v₄ 0) * v₃ 0 := by ring
          _ = titsAutomorphism h (v₄ 0) * v₃ 0 := by
              rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, ← titsAutomorphism_apply]
          _ = titsAutomorphism h (v₃ 0) * v₄ 0 := h32
          _ = (v₃ 0 ^ (2 ^ (h + 1) - 1) * v₃ 0) * v₄ 0 := by
              rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, ← titsAutomorphism_apply]
          _ = _ := by ring
      exact ((pow_titsSubOne_inj h).mp (mul_left_cancel₀ (mul_ne_zero hx4 hx3) hmul)).symm
    have hc52 : ∀ u₁ u₂ : Vec4 h,
        (tripPolyA h u₁ * tripPolyB h u₂).coeff (m2 5 2) = u₁ 0 * u₂ 1 := fun u₁ u₂ ↦ by
      rw [tripPolyA_eq_monomial, tripPolyB_eq_monomial]
      simp only [add_mul, mul_add, monomial_m2_mul, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, coeff_monomial_m2]; simp
    have hy_eq : v₃ 1 = v₄ 1 := by
      have h52 := congrArg (fun P : Poly2 h ↦ P.coeff (m2 5 2)) hAB
      rw [hc52 v₄ v₃, hc52 v₃ v₄, ← hx_eq] at h52; exact mul_left_cancel₀ hx3 h52
    have hB_eq : tripPolyB h v₃ = tripPolyB h v₄ := by
      rw [tripPolyB_eq, tripPolyB_eq, hx_eq, hy_eq]
    have hB3_ne : tripPolyB h v₃ ≠ 0 := by
      intro hB0
      have hev := congrArg (MvPolynomial.eval ![0, 0]) hB0
      rw [eval_zero_tripPolyB, map_zero] at hev
      exact pow_ne_zero _ hx3 hev
    have hC_eq : tripPolyC h v₃ = tripPolyC h v₄ :=
      mul_left_cancel₀ hB3_ne (by rw [← hB_eq] at hBC; exact hBC)
    have hw_eq : v₃ 3 = v₄ 3 := by
      have hc42 := congrArg (fun P : Poly2 h ↦
        P.coeff (Finsupp.single 0 4 + Finsupp.single 1 2)) hC_eq
      rwa [coeff_tripPolyC_4_2, coeff_tripPolyC_4_2] at hc42
    have hz_eq : v₃ 2 = v₄ 2 := by
      have hc11 := congrArg (fun P : Poly2 h ↦
        P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) hC_eq
      rw [coeff_tripPolyC_1_1, coeff_tripPolyC_1_1, hx_eq] at hc11
      have hσx : titsAutomorphism h (v₄ 0) ≠ 0 :=
        (map_ne_zero_iff (titsAutomorphism h) (titsAutomorphism_injective h)).mpr hx4
      exact add_left_cancel (mul_left_cancel₀ hσx hc11)
    exact hne (by rw [eq_vec4 v₃, eq_vec4 v₄, hx_eq, hy_eq, hz_eq, hw_eq])

private lemma false_of_quadG_eq_zero_of_ne_zero (h : ℕ) {v₃ v₄ : Vec4 h}
    (hx3 : v₃ 0 ≠ 0) (hΔ : quadDelta h v₃ v₄ ≠ 0) (hG : quadG h v₃ v₄ = 0) : False := by
  obtain ⟨H, M, N, hE, hΔ_eq, hN, hMN⟩ :=
    exists_gcd_factorization_mvPolynomial (quadE h v₃ v₄) (quadDelta h v₃ v₄) hΔ
  have hH : H ≠ 0 := left_ne_zero_of_mul (hΔ_eq ▸ hΔ)
  have hHstar : titsStar h H ≠ 0 := (titsStar_eq_zero_iff h).not.mpr hH
  have hΔstar : titsStar h (quadDelta h v₃ v₄) ≠ 0 := (titsStar_eq_zero_iff h).not.mpr hΔ
  have hFΔ : quadF h v₃ v₄ * titsStar h (quadDelta h v₃ v₄) =
      titsStar h (quadE h v₃ v₄) * quadDelta h v₃ v₄ := (poly_add_eq_zero.mp hG).symm
  have hid : tripPolyA h v₃ * quadF h v₃ v₄ + tripPolyB h v₃ * quadE h v₃ v₄ +
      tripPolyC h v₃ * quadDelta h v₃ v₄ = 0 := by
    rw [quadF, quadE, quadDelta]
    linear_combination poly_add_self h (tripPolyA h v₃ * tripPolyB h v₄ * tripPolyC h v₃) +
      poly_add_self h (tripPolyA h v₃ * tripPolyB h v₃ * tripPolyC h v₄) +
      poly_add_self h (tripPolyB h v₃ * tripPolyA h v₄ * tripPolyC h v₃)
  have h_step1 : titsStar h (tripPolyA h v₃) * quadE h v₃ v₄ ^ 2 +
      titsStar h (tripPolyB h v₃) * quadF h v₃ v₄ * quadDelta h v₃ v₄ +
      titsStar h (tripPolyC h v₃) * quadDelta h v₃ v₄ ^ 2 = 0 := by
    have hst : titsStar h (tripPolyA h v₃) * titsStar h (quadF h v₃ v₄) +
        titsStar h (tripPolyB h v₃) * titsStar h (quadE h v₃ v₄) +
        titsStar h (tripPolyC h v₃) * titsStar h (quadDelta h v₃ v₄) = 0 := by
      simpa only [map_add, map_mul, map_zero] using congrArg (titsStar h) hid
    have hFstar : titsStar h (quadF h v₃ v₄) * quadDelta h v₃ v₄ ^ 2 =
        quadE h v₃ v₄ ^ 2 * titsStar h (quadDelta h v₃ v₄) := by
      simpa only [map_mul, titsStar_titsStar] using congrArg (titsStar h) hFΔ
    have hmul : titsStar h (quadDelta h v₃ v₄) *
        (titsStar h (tripPolyA h v₃) * quadE h v₃ v₄ ^ 2 +
          titsStar h (tripPolyB h v₃) * quadF h v₃ v₄ * quadDelta h v₃ v₄ +
          titsStar h (tripPolyC h v₃) * quadDelta h v₃ v₄ ^ 2) = 0 := by
      calc _ = titsStar h (tripPolyA h v₃) *
              (quadE h v₃ v₄ ^ 2 * titsStar h (quadDelta h v₃ v₄)) +
            titsStar h (tripPolyB h v₃) * quadDelta h v₃ v₄ *
              (quadF h v₃ v₄ * titsStar h (quadDelta h v₃ v₄)) +
            titsStar h (tripPolyC h v₃) * titsStar h (quadDelta h v₃ v₄) *
              quadDelta h v₃ v₄ ^ 2 := by ring
        _ = titsStar h (tripPolyA h v₃) *
              (titsStar h (quadF h v₃ v₄) * quadDelta h v₃ v₄ ^ 2) +
            titsStar h (tripPolyB h v₃) * quadDelta h v₃ v₄ *
              (titsStar h (quadE h v₃ v₄) * quadDelta h v₃ v₄) +
            titsStar h (tripPolyC h v₃) * titsStar h (quadDelta h v₃ v₄) *
              quadDelta h v₃ v₄ ^ 2 := by rw [hFstar, hFΔ]
        _ = quadDelta h v₃ v₄ ^ 2 *
              (titsStar h (tripPolyA h v₃) * titsStar h (quadF h v₃ v₄) +
                titsStar h (tripPolyB h v₃) * titsStar h (quadE h v₃ v₄) +
                titsStar h (tripPolyC h v₃) * titsStar h (quadDelta h v₃ v₄)) := by ring
        _ = 0 := by rw [hst, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left hΔstar
  have heq_quad : tripPolyA h v₃ * titsStar h (tripPolyA h v₃) * quadE h v₃ v₄ ^ 2 +
      tripPolyB h v₃ * titsStar h (tripPolyB h v₃) * quadE h v₃ v₄ * quadDelta h v₃ v₄ +
      (titsStar h (tripPolyB h v₃) * tripPolyC h v₃ +
        tripPolyA h v₃ * titsStar h (tripPolyC h v₃)) * quadDelta h v₃ v₄ ^ 2 = 0 := by
    have hcomb : tripPolyA h v₃ * titsStar h (tripPolyA h v₃) * quadE h v₃ v₄ ^ 2 +
          tripPolyB h v₃ * titsStar h (tripPolyB h v₃) * quadE h v₃ v₄ * quadDelta h v₃ v₄ +
          (titsStar h (tripPolyB h v₃) * tripPolyC h v₃ +
            tripPolyA h v₃ * titsStar h (tripPolyC h v₃)) * quadDelta h v₃ v₄ ^ 2 =
        tripPolyA h v₃ * (titsStar h (tripPolyA h v₃) * quadE h v₃ v₄ ^ 2 +
          titsStar h (tripPolyB h v₃) * quadF h v₃ v₄ * quadDelta h v₃ v₄ +
          titsStar h (tripPolyC h v₃) * quadDelta h v₃ v₄ ^ 2) +
        titsStar h (tripPolyB h v₃) * quadDelta h v₃ v₄ *
          (tripPolyA h v₃ * quadF h v₃ v₄ + tripPolyB h v₃ * quadE h v₃ v₄ +
            tripPolyC h v₃ * quadDelta h v₃ v₄) := by
      ring_nf; simp only [poly_two, mul_zero, add_zero]
    rw [h_step1, hid, mul_zero, mul_zero, add_zero] at hcomb
    exact hcomb
  have hdvd_mul : N ∣ tripPolyA h v₃ * titsStar h (tripPolyA h v₃) * M ^ 2 := by
    have hmul_H : H ^ 2 * (tripPolyA h v₃ * titsStar h (tripPolyA h v₃) * M ^ 2 +
        tripPolyB h v₃ * titsStar h (tripPolyB h v₃) * M * N +
        (titsStar h (tripPolyB h v₃) * tripPolyC h v₃ +
          tripPolyA h v₃ * titsStar h (tripPolyC h v₃)) * N ^ 2) = 0 := by
      calc _ = tripPolyA h v₃ * titsStar h (tripPolyA h v₃) * (H * M) ^ 2 +
              tripPolyB h v₃ * titsStar h (tripPolyB h v₃) * (H * M) * (H * N) +
              (titsStar h (tripPolyB h v₃) * tripPolyC h v₃ +
                tripPolyA h v₃ * titsStar h (tripPolyC h v₃)) * (H * N) ^ 2 := by ring
        _ = 0 := by rw [← hE, ← hΔ_eq]; exact heq_quad
    have hMN_eq := (mul_eq_zero.mp hmul_H).resolve_left (pow_ne_zero 2 hH)
    refine ⟨tripPolyB h v₃ * titsStar h (tripPolyB h v₃) * M +
        (titsStar h (tripPolyB h v₃) * tripPolyC h v₃ +
          tripPolyA h v₃ * titsStar h (tripPolyC h v₃)) * N,
      poly_add_eq_zero.mp (by linear_combination hMN_eq)⟩
  rcases (hMN.symm.pow_right (n := 2)).dvd_of_dvd_mul_right hdvd_mul with ⟨Q, hQ⟩
  set m₀ := MvPolynomial.eval ![0, 0] M; set n₀ := MvPolynomial.eval ![0, 0] N
  have hn₀ : n₀ ≠ 0 := by
    intro hn0
    have hev := congrArg (MvPolynomial.eval ![0, 0]) hQ
    rw [map_mul, eval_titsStar_zero, eval_zero_tripPolyA, map_mul] at hev
    change v₃ 0 ^ (titsPow h + 1) * titsAutomorphism h (v₃ 0 ^ (titsPow h + 1)) =
      n₀ * MvPolynomial.eval ![0, 0] Q at hev
    rw [hn0, zero_mul] at hev
    exact mul_ne_zero (pow_ne_zero _ hx3)
      ((map_ne_zero_iff (titsAutomorphism h) (titsAutomorphism_injective h)).mpr
        (pow_ne_zero _ hx3)) hev
  have heq1 : titsStar h M * H * N = quadF h v₃ v₄ * titsStar h N := by
    have hG' := hFΔ.symm; rw [hE, hΔ_eq, map_mul, map_mul] at hG'
    exact mul_left_cancel₀ hHstar (by linear_combination hG')
  have heq2 : tripPolyA h v₃ * titsStar h M * N + tripPolyB h v₃ * M * titsStar h N +
      tripPolyC h v₃ * N * titsStar h N = 0 := by
    have hid' : H * (tripPolyA h v₃ * titsStar h M * N + tripPolyB h v₃ * M * titsStar h N +
        tripPolyC h v₃ * N * titsStar h N) = 0 := by
      calc _ = tripPolyA h v₃ * (titsStar h M * H * N) + tripPolyB h v₃ * (H * M) * titsStar h N +
              tripPolyC h v₃ * (H * N) * titsStar h N := by ring
        _ = (tripPolyA h v₃ * quadF h v₃ v₄ + tripPolyB h v₃ * quadE h v₃ v₄ +
              tripPolyC h v₃ * quadDelta h v₃ v₄) * titsStar h N := by
            rw [heq1, ← hE, ← hΔ_eq]; ring
        _ = 0 := by rw [hid, zero_mul]
    exact (mul_eq_zero.mp hid').resolve_left hH
  have hev2 := congrArg (MvPolynomial.eval ![0, 0]) heq2
  simp only [map_add, map_mul, map_zero, eval_zero_tripPolyA, eval_zero_tripPolyB,
    eval_zero_tripPolyC, eval_titsStar_zero] at hev2
  change v₃ 0 ^ (titsPow h + 1) * titsAutomorphism h m₀ * n₀ +
    v₃ 0 ^ (titsPow h + 1) * m₀ * titsAutomorphism h n₀ +
    v₃ 0 ^ (titsPow h + 1) * n₀ * titsAutomorphism h n₀ = 0 at hev2
  have hrel : titsAutomorphism h m₀ * n₀ + m₀ * titsAutomorphism h n₀ +
      n₀ * titsAutomorphism h n₀ = 0 :=
    (mul_eq_zero.mp (by linear_combination hev2 : v₃ 0 ^ (titsPow h + 1) *
      (titsAutomorphism h m₀ * n₀ + m₀ * titsAutomorphism h n₀ +
        n₀ * titsAutomorphism h n₀) = 0)).resolve_left (pow_ne_zero _ hx3)
  have hn₀σ : titsAutomorphism h n₀ ≠ 0 :=
    (map_ne_zero_iff (titsAutomorphism h) (titsAutomorphism_injective h)).mpr hn₀
  exact titsAutomorphism_add_self_add_one_ne_zero h (m₀ / n₀) (by
    rw [map_div₀]; field_simp; rw [mul_zero]; linear_combination hrel)

private lemma natCard_commonNeighbors_zero_e3_quad_of_inPlane (h : ℕ)
    {u₁ u₂ : Vec4 h} (h10 : u₁ ≠ 0) (h1e3 : u₁ ≠ e3) (h1P : inPlane34 u₁) (h2P : ¬ inPlane34 u₂) :
    Nat.card {w : Vec4 h //
      w ∈ (suzukiTitsGraph h).commonNeighbors 0 e3 ∧
        w ∈ (suzukiTitsGraph h).commonNeighbors u₁ u₂} ≤ 2 := by
  classical
  let _ : Fintype (Fq h) := Fintype.ofFinite _
  let _ : Fintype (Fq h)ˣ := Fintype.ofFinite _
  let S_s := Finset.univ.filter fun s : (Fq h)ˣ ↦
    ∃ t : Fq h, commonNeighborParam h s t ∈
      (suzukiTitsGraph h).commonNeighbors 0 e3 ∩ (suzukiTitsGraph h).neighborSet u₁
  have hS_s : S_s.card ≤ 1 := by
    rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
    exact natCard_s_of_mem_commonNeighbors_zero_e3_of_inPlane h h10 h1e3 h1P
  have hle := natCard_commonNeighbors_zero_e3_sub_le h
    (fun w ↦ w ∈ (suzukiTitsGraph h).commonNeighbors u₁ u₂) S_s 2
    (fun s t hw0 hw12 ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, hw0, hw12.1⟩)
    (fun s _ ↦ by
      let incl : {t : Fq h //
          commonNeighborParam h s t ∈ (suzukiTitsGraph h).commonNeighbors 0 e3 ∧
          commonNeighborParam h s t ∈ (suzukiTitsGraph h).commonNeighbors u₁ u₂} →
          {t : Fq h // commonNeighborParam h s t ∈
            (suzukiTitsGraph h).commonNeighbors 0 e3 ∩ (suzukiTitsGraph h).neighborSet u₂} :=
        fun x ↦ ⟨x.1, x.2.1, x.2.2.2⟩
      have hincl : Function.Injective incl := fun _ _ h12 ↦ Subtype.ext (congrArg (fun z :
        {t : Fq h // commonNeighborParam h s t ∈
          (suzukiTitsGraph h).commonNeighbors 0 e3 ∩ (suzukiTitsGraph h).neighborSet u₂} ↦ z.1) h12)
      exact (Nat.card_le_card_of_injective incl hincl).trans
        (natCard_t_of_mem_commonNeighbors_zero_e3_of_not_inPlane h h2P s))
  exact hle.trans (by omega)

private lemma exists_units_finset_of_poly_root (h : ℕ)
    (v₃ v₄ : Vec4 h) (P : Poly2 h) (hP : P ≠ 0) (hk : P.totalDegree ≤ 25)
    (hmem : ∀ (s : (Fq h)ˣ) (t : Fq h),
      commonNeighborParam h s t ∈ (suzukiTitsGraph h).commonNeighbors v₃ v₄ →
      MvPolynomial.eval ![(s : Fq h), titsAutomorphism h (s : Fq h)] P = 0) :
    ∃ S_s : Finset (Fq h)ˣ, S_s.card ≤ 1250 ∧
      ∀ (s : (Fq h)ˣ) (t : Fq h),
        commonNeighborParam h s t ∈ (suzukiTitsGraph h).commonNeighbors 0 e3 →
        commonNeighborParam h s t ∈ (suzukiTitsGraph h).commonNeighbors v₃ v₄ → s ∈ S_s := by
  classical
  let _ : Fintype (Fq h) := Fintype.ofFinite _
  let R := Finset.univ.filter fun a : Fq h ↦
    MvPolynomial.eval ![a, titsAutomorphism h a] P = 0
  have hR : R.card ≤ 1250 := (card_roots_tits_pair_le h hP hk).trans (by decide)
  let S_s := Finset.univ.filter fun s : (Fq h)ˣ ↦ (s : Fq h) ∈ R
  have hinj : Function.Injective (fun s : S_s ↦ (⟨(s.1 : Fq h),
      (Finset.mem_filter.mp s.2).2⟩ : R)) :=
    fun _ _ h12 ↦ Subtype.ext (Units.ext (congrArg Subtype.val h12))
  have hS : S_s.card ≤ R.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
  exact ⟨S_s, hS.trans hR, fun s t _ hw34 ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem s t hw34⟩⟩⟩

private lemma natCard_commonNeighbors_zero_e3_quad_le (h : ℕ)
    {v₃ v₄ : Vec4 h} (h30 : v₃ ≠ 0) (h3e3 : v₃ ≠ e3) (h40 : v₄ ≠ 0) (h4e3 : v₄ ≠ e3)
    (h34 : v₃ ≠ v₄) (hnotP : ¬ (inPlane34 v₃ ∧ inPlane34 v₄)) :
    Nat.card {w : Vec4 h //
      w ∈ (suzukiTitsGraph h).commonNeighbors 0 e3 ∧
        w ∈ (suzukiTitsGraph h).commonNeighbors v₃ v₄} ≤ 2500 := by
  classical
  let _ : Fintype (Fq h) := Fintype.ofFinite _
  by_cases h3P : inPlane34 v₃
  · exact (natCard_commonNeighbors_zero_e3_quad_of_inPlane h h30 h3e3 h3P
      (fun h4 ↦ hnotP ⟨h3P, h4⟩)).trans (by decide)
  · by_cases h4P : inPlane34 v₄
    · have hswap : Nat.card {w : Vec4 h //
          w ∈ (suzukiTitsGraph h).commonNeighbors 0 e3 ∧
            w ∈ (suzukiTitsGraph h).commonNeighbors v₃ v₄} =
          Nat.card {w : Vec4 h //
          w ∈ (suzukiTitsGraph h).commonNeighbors 0 e3 ∧
            w ∈ (suzukiTitsGraph h).commonNeighbors v₄ v₃} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ by
          rw [@SimpleGraph.commonNeighbors_symm (Vec4 h) (suzukiTitsGraph h) v₃ v₄])
      rw [hswap]
      exact (natCard_commonNeighbors_zero_e3_quad_of_inPlane h h40 h4e3 h4P h3P).trans (by decide)
    · have hS_le : ∃ S_s : Finset (Fq h)ˣ, S_s.card ≤ 1250 ∧
          ∀ s : (Fq h)ˣ, ∀ t : Fq h,
            commonNeighborParam h s t ∈ (suzukiTitsGraph h).commonNeighbors 0 e3 →
            commonNeighborParam h s t ∈ (suzukiTitsGraph h).commonNeighbors v₃ v₄ → s ∈ S_s := by
        by_cases hΔ : quadDelta h v₃ v₄ = 0
        · exact exists_units_finset_of_poly_root h v₃ v₄ (quadF h v₃ v₄)
            (quadF_ne_zero_of_quadDelta_eq_zero h h34 h3P h4P hΔ)
            ((totalDegree_quadF_le h v₃ v₄).trans (by decide)) fun s t hw34 ↦ by
              rw [SimpleGraph.mem_commonNeighbors] at hw34
              have hrel := (quad_eval_relations h v₃ v₄ s t hw34.1.symm hw34.2.symm).2
              rw [hΔ, map_zero, zero_mul] at hrel; exact hrel.symm
        · have hG : quadG h v₃ v₄ ≠ 0 := by
            intro hG0
            by_cases hx3 : v₃ 0 = 0
            · have hx4 : v₄ 0 ≠ 0 := fun hx4 ↦ hΔ (by
                have hA3 : tripPolyA h v₃ = 0 := by rw [tripPolyA_eq]; simp [hx3]
                have hA4 : tripPolyA h v₄ = 0 := by rw [tripPolyA_eq]; simp [hx4]
                simp [quadDelta, hA3, hA4])
              rw [show quadDelta h v₃ v₄ = quadDelta h v₄ v₃ from add_comm _ _] at hΔ
              rw [show quadG h v₃ v₄ = quadG h v₄ v₃ from by
                rw [quadG, show quadE h v₃ v₄ = quadE h v₄ v₃ from add_comm _ _,
                  show quadDelta h v₃ v₄ = quadDelta h v₄ v₃ from add_comm _ _,
                  show quadF h v₃ v₄ = quadF h v₄ v₃ from add_comm _ _]; rfl] at hG0
              exact false_of_quadG_eq_zero_of_ne_zero h hx4 hΔ hG0
            · exact false_of_quadG_eq_zero_of_ne_zero h hx3 hΔ hG0
          exact exists_units_finset_of_poly_root h v₃ v₄ (quadG h v₃ v₄) hG
            (totalDegree_quadG_le h v₃ v₄) fun s t hw34 ↦ by
              rw [SimpleGraph.mem_commonNeighbors] at hw34
              obtain ⟨hrelE, hrelF⟩ := quad_eval_relations h v₃ v₄ s t hw34.1.symm hw34.2.symm
              rw [quadG, map_add, map_mul, map_mul, eval_titsStar_pair, eval_titsStar_pair,
                ← hrelE, ← hrelF, map_mul]
              ring_nf; simp [fq_two]
      obtain ⟨S_s, hS_s, hS_mem⟩ := hS_le
      have hle := natCard_commonNeighbors_zero_e3_sub_le h
        (fun w ↦ w ∈ (suzukiTitsGraph h).commonNeighbors v₃ v₄) S_s 2 hS_mem
        (fun s _ ↦ by
          let incl : {t : Fq h //
              commonNeighborParam h s t ∈ (suzukiTitsGraph h).commonNeighbors 0 e3 ∧
              commonNeighborParam h s t ∈ (suzukiTitsGraph h).commonNeighbors v₃ v₄} →
              {t : Fq h // commonNeighborParam h s t ∈
                (suzukiTitsGraph h).commonNeighbors 0 e3 ∩ (suzukiTitsGraph h).neighborSet v₃} :=
            fun x ↦ ⟨x.1, x.2.1, x.2.2.1⟩
          have hincl : Function.Injective incl := fun _ _ h12 ↦ Subtype.ext (congrArg (fun z :
            {t : Fq h // commonNeighborParam h s t ∈
              (suzukiTitsGraph h).commonNeighbors 0 e3 ∩ (suzukiTitsGraph h).neighborSet v₃} ↦ z.1)
            h12)
          exact (Nat.card_le_card_of_injective incl hincl).trans
            (natCard_t_of_mem_commonNeighbors_zero_e3_of_not_inPlane h h3P s))
      exact hle.trans (by omega)

private def plane34Finset (h : ℕ) : Finset (Vec4 h) :=
  let _ : Fintype (Fq h) := Fintype.ofFinite _
  let _ : DecidableEq (Fq h) := Classical.decEq _
  (Finset.univ ×ˢ Finset.univ).image (fun p : Fq h × Fq h ↦ vec4 0 0 p.1 p.2)

private lemma mem_plane34Finset_iff (h : ℕ) (v : Vec4 h) : v ∈ plane34Finset h ↔ inPlane34 v := by
  let _ : Fintype (Fq h) := Fintype.ofFinite _
  let _ : DecidableEq (Fq h) := Classical.decEq _
  dsimp only [plane34Finset]
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, inPlane34_def]
  refine ⟨by rintro ⟨⟨z, w⟩, rfl⟩; exact ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ ⟨(v 2, v 3), ?_⟩⟩
  conv_rhs => rw [eq_vec4 v, h0, h1]

private def exceptionalPlaneSet (h : ℕ) : Finset (Vec4 h) :=
  let _ : DecidableEq (Fq h) := Classical.decEq _
  plane34Finset h \ {0, e3}

private lemma mem_exceptionalPlaneSet_iff (h : ℕ) (v : Vec4 h) :
    v ∈ exceptionalPlaneSet h ↔ inPlane34 v ∧ v ≠ 0 ∧ v ≠ e3 := by
  let _ : DecidableEq (Fq h) := Classical.decEq _
  dsimp only [exceptionalPlaneSet]
  rw [Finset.mem_sdiff, mem_plane34Finset_iff, Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma card_exceptionalPlaneSet_lt (h : ℕ) :
    (exceptionalPlaneSet h).card < (2 ^ (2 * h + 1)) ^ 2 := by
  let _ : Fintype (Fq h) := Fintype.ofFinite _
  let _ : DecidableEq (Fq h) := Classical.decEq _
  have hFq : Fintype.card (Fq h) = 2 ^ (2 * h + 1) :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 (2 * h + 1) (by omega))
  have hinj : Function.Injective (fun p : Fq h × Fq h ↦ vec4 0 0 p.1 p.2) :=
    fun _ _ h12 ↦ Prod.ext (congrFun h12 2) (congrFun h12 3)
  have hP_card : (plane34Finset h).card = (2 ^ (2 * h + 1)) ^ 2 := by
    dsimp only [plane34Finset]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_univ, hFq, sq]
  have hsub : ({0, e3} : Finset (Vec4 h)) ⊆ plane34Finset h := by
    intro v hv; rw [mem_plane34Finset_iff, inPlane34_def]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [e3_def]
  have hS_card : (exceptionalPlaneSet h).card = (2 ^ (2 * h + 1)) ^ 2 - 2 := by
    dsimp only [exceptionalPlaneSet]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
      Finset.card_pair e3_ne_zero.symm, hP_card]
  rw [hS_card]
  have hq : 2 ≤ 2 ^ (2 * h + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) 2
  have hq2 : 4 ≤ (2 ^ (2 * h + 1)) ^ 2 := by nlinarith
  omega

/-- For every pair of distinct non-adjacent vertices `x, y` in `suzukiTitsGraph h`, there exists a
set `S` of fewer than `q ^ 2` vertices (`q = 2 ^ (2 * h + 1)`) such that for any `z, w` with
`x, y, z, w` pairwise distinct and `¬ (z ∈ S ∧ w ∈ S)`, the common neighborhood of `{x, y, z, w}`
has `Nat.card` at most `2500` (part `(g)`). -/
theorem exists_finset_card_lt_sq_natCard_commonNeighbors_quad_le (h : ℕ)
    {x y : Fin 4 → GaloisField 2 (2 * h + 1)}
    (hne : x ≠ y) (hxy : ¬ (suzukiTitsGraph h).Adj x y) :
    ∃ S : Finset (Fin 4 → GaloisField 2 (2 * h + 1)),
      S.card < (2 ^ (2 * h + 1)) ^ 2 ∧
      ∀ z w : Fin 4 → GaloisField 2 (2 * h + 1),
        x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
        ¬ (z ∈ S ∧ w ∈ S) →
        Nat.card {u : Fin 4 → GaloisField 2 (2 * h + 1) //
          u ∈ (suzukiTitsGraph h).commonNeighbors x y ∧
            u ∈ (suzukiTitsGraph h).commonNeighbors z w} ≤ 2500 := by
  obtain ⟨φ, hφx, hφy⟩ := coArcTransitive_suzukiTitsGraph h hne hxy
    e3_ne_zero.symm (not_adj_zero_e3 h)
  let S : Finset (Vec4 h) := (exceptionalPlaneSet h).map φ.symm.toEquiv.toEmbedding
  refine ⟨S, (Finset.card_map _).trans_lt (card_exceptionalPlaneSet_lt h),
    fun z w hxz hxw hyz hyw hzw hnotS ↦ ?_⟩
  let v₃ := φ z; let v₄ := φ w
  have h30 : v₃ ≠ 0 := fun hv ↦ hxz (φ.injective (hv.trans hφx.symm)).symm
  have h3e3 : v₃ ≠ e3 := fun hv ↦ hyz (φ.injective (hv.trans hφy.symm)).symm
  have h40 : v₄ ≠ 0 := fun hv ↦ hxw (φ.injective (hv.trans hφx.symm)).symm
  have h4e3 : v₄ ≠ e3 := fun hv ↦ hyw (φ.injective (hv.trans hφy.symm)).symm
  have h34 : v₃ ≠ v₄ := fun hv ↦ hzw (φ.injective hv)
  have hmemS : ∀ a : Vec4 h, a ∈ S ↔ φ a ∈ exceptionalPlaneSet h := fun a ↦ by
    simp only [S, Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk]
    exact ⟨(by rintro ⟨b, hb, rfl⟩; simpa using hb), fun ha ↦ ⟨φ a, ha, φ.symm_apply_apply a⟩⟩
  have hnotP : ¬ (inPlane34 v₃ ∧ inPlane34 v₄) := fun hP ↦ hnotS (by
    rw [hmemS z, hmemS w, mem_exceptionalPlaneSet_iff, mem_exceptionalPlaneSet_iff]
    exact ⟨⟨hP.1, h30, h3e3⟩, ⟨hP.2, h40, h4e3⟩⟩)
  let e := commonNeighborsPredEquiv φ hφx hφy
    (fun u ↦ u ∈ (suzukiTitsGraph h).commonNeighbors z w)
  have heq : Nat.card {u : Vec4 h //
      u ∈ (suzukiTitsGraph h).commonNeighbors x y ∧
        u ∈ (suzukiTitsGraph h).commonNeighbors z w} =
      Nat.card {u : Vec4 h //
      u ∈ (suzukiTitsGraph h).commonNeighbors 0 e3 ∧
        u ∈ (suzukiTitsGraph h).commonNeighbors v₃ v₄} := by
    rw [Nat.card_congr e]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun u ↦ ?_)
    simp only [v₃, v₄, SimpleGraph.mem_commonNeighbors]
    rw [← φ.map_rel_iff (a := z) (b := φ.symm u),
      ← φ.map_rel_iff (a := w) (b := φ.symm u), φ.apply_symm_apply]
  rw [heq]; exact natCard_commonNeighbors_zero_e3_quad_le h h30 h3e3 h40 h4e3 h34 hnotP

/-- For every pair of distinct non-adjacent vertices `x, y` in `suzukiTitsGraph h`, there exists a
set `S` of fewer than `q ^ 2` vertices (`q = 2 ^ (2 * h + 1)`) such that for any `z, w` with
`x, y, z, w` pairwise distinct and `¬ (z ∈ S ∧ w ∈ S)`, the common neighborhood of `{x, y, z, w}`
has cardinality at most `2500` (part `(g)`). -/
theorem exists_finset_card_lt_sq_commonNeighbors_quad_le (h : ℕ)
    {x y : Fin 4 → GaloisField 2 (2 * h + 1)}
    (hne : x ≠ y) (hxy : ¬ (suzukiTitsGraph h).Adj x y)
    [Fintype (GaloisField 2 (2 * h + 1))]
    [∀ z w : Fin 4 → GaloisField 2 (2 * h + 1),
      DecidablePred fun u : Fin 4 → GaloisField 2 (2 * h + 1) ↦
        u ∈ (suzukiTitsGraph h).commonNeighbors x y ∧
          u ∈ (suzukiTitsGraph h).commonNeighbors z w] :
    ∃ S : Finset (Fin 4 → GaloisField 2 (2 * h + 1)),
      S.card < (2 ^ (2 * h + 1)) ^ 2 ∧
      ∀ z w : Fin 4 → GaloisField 2 (2 * h + 1),
        x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
        ¬ (z ∈ S ∧ w ∈ S) →
        (Finset.univ.filter fun u ↦
          u ∈ (suzukiTitsGraph h).commonNeighbors x y ∧
            u ∈ (suzukiTitsGraph h).commonNeighbors z w).card ≤ 2500 := by
  obtain ⟨S, hScard, hquad⟩ := exists_finset_card_lt_sq_natCard_commonNeighbors_quad_le h hne hxy
  refine ⟨S, hScard, fun z w hxz hxw hyz hyw hzw hnotS ↦ ?_⟩
  rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
  exact hquad z w hxz hxw hyz hyw hzw hnotS

/-! ### 3. Bundled `lem:suzukitits` summary and non-vacuity at `h = 1` -/

/-- **Suzuki--Tits graph properties (`lem:suzukitits`).** Bundles vertex-transitivity,
arc-transitivity, co-arc-transitivity, edge-disjoint clique decomposition `suzukiTitsCliques h`,
and parts `(a)`--`(g)` for `suzukiTitsGraph h` (`q = 2 ^ (2 * h + 1)`). -/
theorem suzukiTitsGraph_properties (h : ℕ) :
    (∀ u v : Fin 4 → GaloisField 2 (2 * h + 1),
      ∃ φ : suzukiTitsGraph h ≃g suzukiTitsGraph h, φ u = v) ∧
    (∀ u₁ v₁ u₂ v₂ : Fin 4 → GaloisField 2 (2 * h + 1),
      (suzukiTitsGraph h).Adj u₁ v₁ → (suzukiTitsGraph h).Adj u₂ v₂ →
      ∃ φ : suzukiTitsGraph h ≃g suzukiTitsGraph h, φ u₁ = u₂ ∧ φ v₁ = v₂) ∧
    (∀ u₁ v₁ u₂ v₂ : Fin 4 → GaloisField 2 (2 * h + 1),
      u₁ ≠ v₁ → ¬ (suzukiTitsGraph h).Adj u₁ v₁ →
      u₂ ≠ v₂ → ¬ (suzukiTitsGraph h).Adj u₂ v₂ →
      ∃ φ : suzukiTitsGraph h ≃g suzukiTitsGraph h, φ u₁ = u₂ ∧ φ v₁ = v₂) ∧
    (∀ C ∈ suzukiTitsCliques h, (suzukiTitsGraph h).IsNClique (2 ^ (2 * h + 1)) C) ∧
    (∀ x y : Fin 4 → GaloisField 2 (2 * h + 1), (suzukiTitsGraph h).Adj x y →
      ∃! C ∈ suzukiTitsCliques h, x ∈ C ∧ y ∈ C) ∧
    (∀ [DecidableEq (GaloisField 2 (2 * h + 1))]
        {C₁ C₂ : Finset (Fin 4 → GaloisField 2 (2 * h + 1))},
      C₁ ∈ suzukiTitsCliques h → C₂ ∈ suzukiTitsCliques h → C₁ ≠ C₂ →
      (C₁ ∩ C₂).card ≤ 1) ∧
    ((suzukiTitsCliques h).card = (2 ^ (2 * h + 1)) ^ 5 + (2 ^ (2 * h + 1)) ^ 3 ∧
      ∀ C ∈ suzukiTitsCliques h,
        ∃ L : AffineSubspace (GaloisField 2 (2 * h + 1)) (Fin 4 → GaloisField 2 (2 * h + 1)),
          (C : Set (Fin 4 → GaloisField 2 (2 * h + 1))) = L ∧
            Module.finrank (GaloisField 2 (2 * h + 1)) L.direction = 1) ∧
    ((∀ [DecidableEq (GaloisField 2 (2 * h + 1))]
        (v : Fin 4 → GaloisField 2 (2 * h + 1)),
      ((suzukiTitsCliques h).filter (fun C ↦ v ∈ C)).card = (2 ^ (2 * h + 1)) ^ 2 + 1) ∧
      ∀ (v : Fin 4 → GaloisField 2 (2 * h + 1))
        [Fintype ((suzukiTitsGraph h).neighborSet v)],
      (suzukiTitsGraph h).degree v = ((2 ^ (2 * h + 1)) ^ 2 + 1) * (2 ^ (2 * h + 1) - 1)) ∧
    (∀ s : Finset (Fin 4 → GaloisField 2 (2 * h + 1)),
      (suzukiTitsGraph h).IsNClique 3 s → ∃ C ∈ suzukiTitsCliques h, s ⊆ C) ∧
    (∀ x y : Fin 4 → GaloisField 2 (2 * h + 1), (suzukiTitsGraph h).Adj x y →
      Nonempty ((suzukiTitsGraph h).induce ((suzukiTitsGraph h).commonNeighbors x y) ≃g
        (⊤ : SimpleGraph (Fin (2 ^ (2 * h + 1) - 2))))) ∧
    (∀ x y : Fin 4 → GaloisField 2 (2 * h + 1),
      x ≠ y → ¬ (suzukiTitsGraph h).Adj x y →
      Nat.card ((suzukiTitsGraph h).commonNeighbors x y) =
        2 ^ (2 * h + 1) * (2 ^ (2 * h + 1) - 1)) ∧
    (∀ x y z : Fin 4 → GaloisField 2 (2 * h + 1),
      x ≠ y → x ≠ z → y ≠ z →
      Nat.card {w : Fin 4 → GaloisField 2 (2 * h + 1) //
        w ∈ (suzukiTitsGraph h).commonNeighbors x y ∧ (suzukiTitsGraph h).Adj z w} <
        2 * 2 ^ (2 * h + 1)) ∧
    (∀ x y : Fin 4 → GaloisField 2 (2 * h + 1),
      x ≠ y → ¬ (suzukiTitsGraph h).Adj x y →
      ∃ S : Finset (Fin 4 → GaloisField 2 (2 * h + 1)),
        S.card < (2 ^ (2 * h + 1)) ^ 2 ∧
        ∀ z w : Fin 4 → GaloisField 2 (2 * h + 1),
          x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
          ¬ (z ∈ S ∧ w ∈ S) →
          Nat.card {u : Fin 4 → GaloisField 2 (2 * h + 1) //
            u ∈ (suzukiTitsGraph h).commonNeighbors x y ∧
              u ∈ (suzukiTitsGraph h).commonNeighbors z w} ≤ 2500) :=
  ⟨vertexTransitive_suzukiTitsGraph h,
   fun _ _ _ _ h1 h2 ↦ arcTransitive_suzukiTitsGraph h h1 h2,
   fun _ _ _ _ hn1 h1 hn2 h2 ↦ coArcTransitive_suzukiTitsGraph h hn1 h1 hn2 h2,
   fun _ hC ↦ isNClique_of_mem_suzukiTitsCliques h hC,
   fun _ _ hxy ↦ existsUnique_clique_of_adj h hxy,
   fun h1 h2 hne ↦ card_inter_le_one_of_mem_suzukiTitsCliques h h1 h2 hne,
   ⟨card_suzukiTitsCliques h, fun _ hC ↦ exists_affineSubspace_of_mem_suzukiTitsCliques h hC⟩,
   ⟨fun v ↦ card_cliques_containing_vertex h v, fun v _ ↦ degree_suzukiTitsGraph h v⟩,
   fun _ hs ↦ exists_clique_of_isNClique_three h hs,
   fun _ _ hxy ↦ nonempty_iso_top_commonNeighbors_of_adj h hxy,
   fun _ _ hne hxy ↦ natCard_commonNeighbors_of_not_adj h hne hxy,
   fun _ _ _ hxy hxz hyz ↦ natCard_commonNeighbors_triple_lt h hxy hxz hyz,
   fun _ _ hne hxy ↦ exists_finset_card_lt_sq_natCard_commonNeighbors_quad_le h hne hxy⟩

/-- Non-vacuity check at `h = 1` (`q = 8`): `commonNeighborParam 1 1 0` is a common neighbor of
`0` and `e3` where `suzukiTitsQuadForm 1` vanishes, `(0, e3)` has `56` common neighbors,
`(0, e3, e4)` has fewer than `16` common neighbors, and `(0, e3)` admits an exceptional set `S`
of size `62 < 64` for quadruple common neighborhoods. -/
theorem nonvacuity_suzukiTitsNeighborhoods_h1 :
    let p₀ := commonNeighborParam 1 1 0
    p₀ ∈ (suzukiTitsGraph 1).commonNeighbors 0 e3 ∧
      suzukiTitsQuadForm 1 p₀ = 0 ∧
      Nat.card ((suzukiTitsGraph 1).commonNeighbors 0 e3) = 56 ∧
      Nat.card {w : Fin 4 → GaloisField 2 (2 * 1 + 1) //
        w ∈ (suzukiTitsGraph 1).commonNeighbors 0 e3 ∧ (suzukiTitsGraph 1).Adj e4 w} < 16 ∧
      ∃ S : Finset (Fin 4 → GaloisField 2 (2 * 1 + 1)),
        S.card < 64 ∧
        ∀ z w : Fin 4 → GaloisField 2 (2 * 1 + 1),
          0 ≠ z → 0 ≠ w → e3 ≠ z → e3 ≠ w → z ≠ w →
          ¬ (z ∈ S ∧ w ∈ S) →
          Nat.card {u : Fin 4 → GaloisField 2 (2 * 1 + 1) //
            u ∈ (suzukiTitsGraph 1).commonNeighbors 0 e3 ∧
              u ∈ (suzukiTitsGraph 1).commonNeighbors z w} ≤ 2500 := by
  intro p₀
  have hp₀ : p₀ ∈ (suzukiTitsGraph 1).commonNeighbors 0 e3 :=
    (mem_commonNeighbors_zero_e3_iff 1 p₀).mpr ⟨1, 0, rfl⟩
  have hQ : suzukiTitsQuadForm 1 p₀ = 0 :=
    suzukiTitsQuadForm_eq_zero_of_adj_zero 1 hp₀.1
  have hpair : Nat.card ((suzukiTitsGraph 1).commonNeighbors 0 e3) = 56 := by
    rw [natCard_commonNeighbors_zero_e3]; decide
  have h34 : (e3 : Vec4 1) ≠ e4 := by
    intro h; have h2 := congrFun h 2
    rw [e3_def, vec4_two, e4_def, vec4_two] at h2; exact one_ne_zero h2
  have htrip : Nat.card {w : Vec4 1 //
      w ∈ (suzukiTitsGraph 1).commonNeighbors 0 e3 ∧ (suzukiTitsGraph 1).Adj e4 w} < 16 := by
    simpa using natCard_commonNeighbors_triple_lt 1
      (x := 0) (y := e3) (z := e4) e3_ne_zero.symm e4_ne_zero.symm h34
  obtain ⟨S, hScard, hquad⟩ := exists_finset_card_lt_sq_natCard_commonNeighbors_quad_le 1
    (x := 0) (y := e3) e3_ne_zero.symm (not_adj_zero_e3 1)
  exact ⟨hp₀, hQ, hpair, htrip, S, by simpa using hScard, hquad⟩

end

end Papers.arxiv_2609_35361
