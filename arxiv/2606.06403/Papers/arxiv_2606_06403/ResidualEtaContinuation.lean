module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanchita Sharma, "Second-Jet Equivariant
   $\eta$ Separations on Lens Spaces", arXiv:2606.06403, https://arxiv.org/abs/2606.06403.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.OscillatoryDirichlet
public import Papers.arxiv_2606_06403.EquivariantEtaDirichlet

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Analytic.Binomial

/-!
# Residual-Circle Eta Continuation and Donnelly-APS Normalization (`arXiv:2606.06403`, §5.2)

This module constructs the holomorphic continuation `resEtaCont P q δ` of the residual-circle
equivariant `η` Dirichlet series `η^{T²}_{P,q}(s; e^{iδ}, 1)` deterministically from the
partial-fraction decomposition of the deck generating functions `deckPoly P q δ j` / `deckList`
and `OscillatoryDirichlet.oscillatoryDirichletCont`, avoiding any `dite ... 0` or existential
choice fallbacks.

## Main definitions

* `Papers.arxiv_2606_06403.resEtaDeckCont`: explicit constructive holomorphic continuation for
  the `j`-th deck summand (`1 ≤ j ≤ P - 1`) on `{s : ℂ | -1 < s.re}`.
* `Papers.arxiv_2606_06403.resEtaCont`: sum of `resEtaDeckCont` over `1 ≤ j ≤ P - 1`.
* `Papers.arxiv_2606_06403.spinLiftRep`: odd spin-lift representative `Q(q)` modulo `2P`.

## Main results

* `Papers.arxiv_2606_06403.analyticOnNhd_resEtaCont`,
  `Papers.arxiv_2606_06403.resEtaCont_hasSum`,
  `Papers.arxiv_2606_06403.resEtaCont_unique`: holomorphic continuation to
  `{s : ℂ | -1 < s.re}`, agreement with `t2EtaFun P q (Circle.exp δ) 1 s` on `6 < s.re`, and
  analytic uniqueness across every non-singular angle `∀ j ∈ Ico 1 P, sin(π j / P + δ) ≠ 0`.
* `Papers.arxiv_2606_06403.resEtaCont_zero_eq`,
  `Papers.arxiv_2606_06403.resEtaCont_zero_eq_spinLiftRep`: exact Donnelly-APS deck-sum
  evaluation `κ_P = 1 / (2 P)` at `s = 0` (`lem:donnelly-aps-normalization-factor`), together with
  convenience wrappers on `{δ : ℝ | |δ| < π / P}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_06403

open Complex Filter
open scoped Topology

/-! ### Deterministic partial-fraction decomposition and constructive deck continuation (§5.2) -/

private def localBinomPoly (r : ℕ) : Polynomial ℂ :=
  Polynomial.C (r.factorial : ℂ)⁻¹ *
    ∏ i ∈ Finset.range r, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℂ))

private lemma localBinomPoly_natDegree (r : ℕ) : (localBinomPoly r).natDegree = r := by
  have hfac : (r.factorial : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
  rw [localBinomPoly, Polynomial.natDegree_C_mul hfac,
    Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_add_C _,
    Finset.sum_congr rfl fun i _ ↦ Polynomial.natDegree_X_add_C ((i + 1 : ℕ) : ℂ)]
  simp

private lemma localBinomPoly_eval_natCast (r k : ℕ) :
    (localBinomPoly r).eval (k : ℂ) = ((k + r).choose r : ℂ) := by
  rw [localBinomPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hprod :
      (∏ i ∈ Finset.range r, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℂ)).eval (k : ℂ)) =
      ((r.factorial * (k + r).choose r : ℕ) : ℂ) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.prod_range_succ, ih, show k + (r + 1) = (k + r) + 1 by omega,
        Nat.succ_descFactorial_succ]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      ring
  rw [hprod]; push_cast
  have hfac : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  field_simp [hfac]

private lemma oscillatoryDirichletCont_localBinomPoly_zero {x : ℝ} (r : ℕ) {w : ℂ}
    (hw_ne : w ≠ 1) :
    OscillatoryDirichlet.oscillatoryDirichletCont (r + 2) (localBinomPoly r) x w 0 =
      1 / (1 - w) ^ (r + 1) := by
  have hm : (localBinomPoly r).natDegree < r + 2 := by rw [localBinomPoly_natDegree]; omega
  rw [OscillatoryDirichlet.oscillatoryDirichletCont_zero hm x w, localBinomPoly_natDegree]
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw_ne.symm
  have heq : (∑ j ∈ Finset.range (r + 1), w ^ j / (1 - w) ^ (j + 1) *
      OscillatoryDirichlet.forwardDiff j (fun k ↦ (localBinomPoly r).eval (k : ℂ)) 0) =
      (1 / (1 - w)) * ∑ j ∈ Finset.range (r + 1), (w / (1 - w)) ^ j * (r.choose j : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcongr :
        OscillatoryDirichlet.forwardDiff j (fun k ↦ (localBinomPoly r).eval (k : ℂ)) 0 =
        OscillatoryDirichlet.forwardDiff j (fun k ↦ ((k + r).choose r : ℂ)) 0 := by
      congr 1; ext k; exact localBinomPoly_eval_natCast r k
    rw [hcongr, OscillatoryDirichlet.forwardDiff_choose_at_zero r j,
      ite_eq_left_iff.mpr (fun h ↦ (h hj_le).elim), div_pow, pow_succ']
    field_simp [h1w]
  have hbin : (∑ j ∈ Finset.range (r + 1), (w / (1 - w)) ^ j * (r.choose j : ℂ)) =
      (w / (1 - w) + 1) ^ r := by
    rw [add_pow]; refine Finset.sum_congr rfl fun j _ ↦ by simp
  have hadd : w / (1 - w) + 1 = 1 / (1 - w) := by field_simp [h1w]; ring
  rw [heq, hbin, hadd, one_div_pow]
  field_simp [h1w]
  rw [pow_succ']

private lemma list_mul_sum {α : Type*} (c : ℂ) (l : List α) (g : α → ℂ) :
    c * (l.map g).sum = (l.map fun a ↦ c * g a).sum := by
  induction l with | nil => simp | cons a l ih => simp [mul_add, ih]

private lemma list_sum_mul {α : Type*} (l : List α) (g : α → ℂ) (c : ℂ) :
    (l.map g).sum * c = (l.map fun a ↦ g a * c).sum := by
  induction l with | nil => simp | cons a l ih => simp [add_mul, ih]

private lemma one_div_one_sub_mul_one_sub {a b t : ℂ} (hab : a ≠ b)
    (ha : 1 - a * t ≠ 0) (hb : 1 - b * t ≠ 0) :
    1 / ((1 - a * t) * (1 - b * t)) =
      (a / (a - b)) / (1 - a * t) + (-b / (a - b)) / (1 - b * t) := by
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
  rw [div_div, div_div, div_add_div _ _ (mul_ne_zero hsub ha) (mul_ne_zero hsub hb),
    div_eq_div_iff (mul_ne_zero ha hb) (mul_ne_zero (mul_ne_zero hsub ha) (mul_ne_zero hsub hb))]
  ring

private def localPartialFracDistinct (u w : ℂ) : ℕ → List (ℂ × ℂ × ℕ)
  | 0 => [(u / (u - w), u, 0), (-w / (u - w), w, 0)]
  | r + 1 =>
    (localPartialFracDistinct u w r).flatMap fun p ↦
      @ite _ (p.2.1 = u) (Classical.propDecidable _)
        [(p.1, u, p.2.2 + 1)]
        [(p.1 * u / (u - w), u, 0), (-p.1 * w / (u - w), w, 0)]

private lemma localPartialFracDistinct_spec (u w : ℂ) (huw : u ≠ w) (r : ℕ) :
    (∀ p ∈ localPartialFracDistinct u w r,
        (p.2.1 = u ∧ p.2.2 ≤ r) ∨ (p.2.1 = w ∧ p.2.2 = 0)) ∧
      ∀ t : ℂ, 1 - u * t ≠ 0 → 1 - w * t ≠ 0 →
        1 / ((1 - u * t) ^ (r + 1) * (1 - w * t)) =
          ((localPartialFracDistinct u w r).map fun p ↦
            p.1 / (1 - p.2.1 * t) ^ (p.2.2 + 1)).sum := by
  induction r with
  | zero =>
    refine ⟨by simp [localPartialFracDistinct], fun t hu hw ↦ ?_⟩
    simpa [localPartialFracDistinct, pow_one] using one_div_one_sub_mul_one_sub huw hu hw
  | succ r ih =>
    obtain ⟨hl_mem, hl_eq⟩ := ih
    let step : ℂ × ℂ × ℕ → List (ℂ × ℂ × ℕ) := fun p ↦
      @ite _ (p.2.1 = u) (Classical.propDecidable _)
        [(p.1, u, p.2.2 + 1)]
        [(p.1 * u / (u - w), u, 0), (-p.1 * w / (u - w), w, 0)]
    refine ⟨?_, ?_⟩
    · intro p hp
      rw [localPartialFracDistinct, List.mem_flatMap] at hp
      obtain ⟨q, hq_mem, hq_in⟩ := hp
      change p ∈ step q at hq_in
      rcases hl_mem q hq_mem with ⟨hqu, hqs⟩ | ⟨hqw, _⟩
      · dsimp only [step] at hq_in
        rw [hqu] at hq_in
        simp only [ite_true, List.mem_singleton] at hq_in
        subst hq_in; exact Or.inl ⟨rfl, Nat.succ_le_succ hqs⟩
      · dsimp only [step] at hq_in
        rw [hqw, ite_eq_right_iff.mpr fun h ↦ (huw h.symm).elim] at hq_in
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_in
        rcases hq_in with rfl | rfl <;> simp
    · intro t hu hw
      have hsp : 1 / ((1 - u * t) ^ (r + 2) * (1 - w * t)) =
          (1 / (1 - u * t)) * (1 / ((1 - u * t) ^ (r + 1) * (1 - w * t))) := by
        rw [div_mul_div_comm, one_mul, ← mul_assoc, ← pow_succ']
      rw [hsp, hl_eq t hu hw, list_mul_sum, localPartialFracDistinct]
      change (((localPartialFracDistinct u w r).map fun a ↦
          (1 / (1 - u * t)) * (a.1 / (1 - a.2.1 * t) ^ (a.2.2 + 1))).sum) =
        (((localPartialFracDistinct u w r).flatMap step).map fun p ↦
          p.1 / (1 - p.2.1 * t) ^ (p.2.2 + 1)).sum
      clear hl_eq
      suffices hlist : ∀ l : List (ℂ × ℂ × ℕ),
          (∀ x ∈ l, (x.2.1 = u ∧ x.2.2 ≤ r) ∨ (x.2.1 = w ∧ x.2.2 = 0)) →
          (l.map fun a ↦ (1 / (1 - u * t)) * (a.1 / (1 - a.2.1 * t) ^ (a.2.2 + 1))).sum =
            ((l.flatMap step).map fun p ↦ p.1 / (1 - p.2.1 * t) ^ (p.2.2 + 1)).sum from
        hlist (localPartialFracDistinct u w r) hl_mem
      intro l hl_m
      induction l with
      | nil => simp
      | cons q l ih_l =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
          List.sum_append]
        rw [ih_l fun x hx ↦ hl_m x (List.mem_cons_of_mem q hx)]
        congr 1
        rcases hl_m q List.mem_cons_self with ⟨hqu, _⟩ | ⟨hqw, hqs⟩
        · dsimp only [step]
          rw [hqu]
          simp only [ite_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [div_mul_div_comm, one_mul, ← pow_succ']
        · dsimp only [step]
          rw [hqw, ite_eq_right_iff.mpr fun h ↦ (huw h.symm).elim]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            zero_add, pow_one, hqs]
          have h0 := one_div_one_sub_mul_one_sub huw hu hw
          have h1 : (1 / (1 - u * t)) * (q.1 / (1 - w * t)) =
              q.1 * (1 / ((1 - u * t) * (1 - w * t))) := by
            rw [div_mul_div_comm, mul_div_assoc', one_mul, mul_one]
          rw [h1, h0]; ring

private def localPolyDivOneSubMulX (q : Polynomial ℂ) (w : ℂ) : Polynomial ℂ × ℂ :=
  (Polynomial.C (-w⁻¹) * (q /ₘ (Polynomial.X - Polynomial.C w⁻¹)), q.eval w⁻¹)

private lemma localPolyDivOneSubMulX_spec (q : Polynomial ℂ) {w : ℂ} (hw : w ≠ 0) :
    (localPolyDivOneSubMulX q w).1.natDegree ≤ q.natDegree ∧
      ∀ t : ℂ, 1 - w * t ≠ 0 →
        q.eval t / (1 - w * t) =
          (localPolyDivOneSubMulX q w).1.eval t + (localPolyDivOneSubMulX q w).2 / (1 - w * t) := by
  let d := Polynomial.X - Polynomial.C w⁻¹
  have hd : d.Monic := Polynomial.monic_X_sub_C w⁻¹
  refine ⟨?_, fun t ht ↦ ?_⟩
  · have hdiv_deg : (q /ₘ d).natDegree ≤ q.natDegree := by
      rw [Polynomial.natDegree_divByMonic q hd]; exact Nat.sub_le _ _
    exact (Polynomial.natDegree_C_mul_le _ _).trans hdiv_deg
  · have hq := Polynomial.modByMonic_add_div q d
    have hrem : q %ₘ d = Polynomial.C (q.eval w⁻¹) :=
      Polynomial.modByMonic_X_sub_C_eq_C_eval q w⁻¹
    have heval := congr_arg (fun P : Polynomial ℂ ↦ P.eval t) hq
    rw [hrem] at heval
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, d] at heval
    have hpoly_eq : q.eval t =
        (Polynomial.C (-w⁻¹) * (q /ₘ d)).eval t * (1 - w * t) + q.eval w⁻¹ := by
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      calc q.eval t = q.eval w⁻¹ + (t - w⁻¹) * (q /ₘ d).eval t := heval.symm
        _ = (-w⁻¹ * (q /ₘ d).eval t) * (1 - w * t) + q.eval w⁻¹ := by field_simp [hw]; ring
    dsimp only [localPolyDivOneSubMulX]
    dsimp only [d] at hpoly_eq
    rw [hpoly_eq, add_div, mul_div_cancel_right₀ _ ht]

private def localPartialFracTermStep (w : ℂ) :
    List (ℂ × ℂ × ℕ) → List (ℂ × ℂ × ℕ)
  | [] => []
  | p :: ls =>
    @ite _ (p.2.1 = w) (Classical.propDecidable _)
      ((p.1, w, p.2.2 + 1) :: localPartialFracTermStep w ls)
      (((localPartialFracDistinct p.2.1 w p.2.2).map fun y ↦ (p.1 * y.1, y.2.1, y.2.2)) ++
        localPartialFracTermStep w ls)

private lemma localPartialFracTermStep_spec (w : ℂ) (L' : List ℂ)
    (ls : List (ℂ × ℂ × ℕ)) (hls : ∀ p ∈ ls, p.2.1 ∈ L' ∧ p.2.2 < L'.length) :
    (∀ p ∈ localPartialFracTermStep w ls,
        p.2.1 ∈ w :: L' ∧ p.2.2 < (w :: L').length) ∧
      ∀ t : ℂ, (∀ u ∈ w :: L', 1 - u * t ≠ 0) →
        (ls.map fun p ↦ (p.1 / (1 - p.2.1 * t) ^ (p.2.2 + 1)) / (1 - w * t)).sum =
          ((localPartialFracTermStep w ls).map fun p ↦
            p.1 / (1 - p.2.1 * t) ^ (p.2.2 + 1)).sum := by
  induction ls with
  | nil => simp [localPartialFracTermStep]
  | cons p ls ih =>
    obtain ⟨hls1_mem, hls1_eq⟩ := ih fun x hx ↦ hls x (List.mem_cons_of_mem p hx)
    have hp_mem := hls p List.mem_cons_self
    dsimp only [localPartialFracTermStep]
    by_cases hpu : p.2.1 = w
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hpu).elim]
      refine ⟨?_, fun t ht ↦ ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨List.mem_cons_self, by simp [Nat.succ_lt_succ hp_mem.2]⟩
        · exact hls1_mem x hx'
      · simp only [List.map_cons, List.sum_cons, hls1_eq t ht, hpu]
        congr 1
        rw [div_div, ← pow_succ]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hpu h).elim]
      obtain ⟨hld_mem, hld_eq⟩ := localPartialFracDistinct_spec p.2.1 w hpu p.2.2
      let ld' := (localPartialFracDistinct p.2.1 w p.2.2).map fun y ↦ (p.1 * y.1, y.2.1, y.2.2)
      refine ⟨?_, fun t ht ↦ ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx_ld | hx_ls
        · rw [List.mem_map] at hx_ld; obtain ⟨y, hy_mem, rfl⟩ := hx_ld
          rcases hld_mem y hy_mem with ⟨hyu, hys⟩ | ⟨hyw, hys⟩
          · exact ⟨hyu ▸ List.mem_cons_of_mem w hp_mem.1,
              by simp [hys.trans_lt (Nat.lt_succ_of_lt hp_mem.2)]⟩
          · exact ⟨hyw ▸ List.mem_cons_self, by simp [hys]⟩
        · exact hls1_mem x hx_ls
      · simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
          hls1_eq t ht]
        congr 1
        have hpu_nz : 1 - p.2.1 * t ≠ 0 := ht p.2.1 (List.mem_cons_of_mem w hp_mem.1)
        have hw_nz : 1 - w * t ≠ 0 := ht w List.mem_cons_self
        have hd := hld_eq t hpu_nz hw_nz
        have hld'_sum : (ld'.map fun y ↦ y.1 / (1 - y.2.1 * t) ^ (y.2.2 + 1)).sum =
            p.1 * ((localPartialFracDistinct p.2.1 w p.2.2).map fun y ↦
              y.1 / (1 - y.2.1 * t) ^ (y.2.2 + 1)).sum := by
          simp only [ld', List.map_map, Function.comp_def, list_mul_sum]
          exact congrArg List.sum (List.map_congr_left fun y _ ↦ (mul_div_assoc' _ _ _).symm)
        have h1 : (p.1 / (1 - p.2.1 * t) ^ (p.2.2 + 1)) / (1 - w * t) =
            p.1 * (1 / ((1 - p.2.1 * t) ^ (p.2.2 + 1) * (1 - w * t))) := by
          rw [div_div, mul_div_assoc', mul_one]
        rw [h1, hd, ← hld'_sum]

private noncomputable def localPartialFracList
    (L : List ℂ) (A : Polynomial ℂ) : Polynomial ℂ × List (ℂ × ℂ × ℕ) :=
  match L with
  | [] => (A, [])
  | w :: L' =>
    let res := localPartialFracList L' A
    @ite _ (w = 0) (Classical.propDecidable _) res
      (let dc := localPolyDivOneSubMulX res.1 w
      (dc.1, (dc.2, w, 0) :: localPartialFracTermStep w res.2))

private lemma localPartialFracList_spec (L : List ℂ) (A : Polynomial ℂ) :
    (localPartialFracList L A).1.natDegree ≤ A.natDegree ∧
      (∀ p ∈ (localPartialFracList L A).2, p.2.1 ∈ L ∧ p.2.2 < L.length) ∧
      ∀ t : ℂ, (∀ w ∈ L, 1 - w * t ≠ 0) →
        A.eval t / (L.map (fun w ↦ 1 - w * t)).prod =
          (localPartialFracList L A).1.eval t +
            ((localPartialFracList L A).2.map fun p ↦ p.1 / (1 - p.2.1 * t) ^ (p.2.2 + 1)).sum := by
  induction L generalizing A with
  | nil => exact ⟨le_rfl, fun _ hp ↦ by simp [localPartialFracList] at hp, fun _ _ ↦ by
      simp [localPartialFracList]⟩
  | cons w L' ih =>
    obtain ⟨hq₀_deg, hterms₀_mem, hterms₀_eq⟩ := ih A
    dsimp only [localPartialFracList]
    by_cases hw0 : w = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hw0).elim]
      refine ⟨hq₀_deg, fun p hp ↦ ?_, fun t ht ↦ ?_⟩
      · exact ⟨List.mem_cons_of_mem w (hterms₀_mem p hp).1,
          (hterms₀_mem p hp).2.trans (Nat.lt_succ_self _)⟩
      · simp only [List.map_cons, List.prod_cons, hw0, zero_mul, sub_zero, one_mul]
        exact hterms₀_eq t fun u hu ↦ ht u (List.mem_cons_of_mem w hu)
    · rw [ite_eq_right_iff.mpr fun h ↦ (hw0 h).elim]
      obtain ⟨hq₁_deg, hq₁_eq⟩ := localPolyDivOneSubMulX_spec (localPartialFracList L' A).1 hw0
      obtain ⟨hterms₁_mem, hterms₁_eq⟩ :=
        localPartialFracTermStep_spec w L' (localPartialFracList L' A).2 hterms₀_mem
      refine ⟨hq₁_deg.trans hq₀_deg, ?_, fun t ht ↦ ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨List.mem_cons_self, by simp⟩
        · exact hterms₁_mem p hp'
      · have hw_nz : 1 - w * t ≠ 0 := ht w List.mem_cons_self
        have hL'_eq := hterms₀_eq t fun u hu ↦ ht u (List.mem_cons_of_mem w hu)
        rw [List.map_cons, List.prod_cons, mul_comm (1 - w * t), ← div_div, hL'_eq, add_div,
          hq₁_eq t hw_nz, div_eq_mul_inv (List.map _ (localPartialFracList L' A).2).sum,
          list_sum_mul]
        have hdiv_eq :
            ((localPartialFracList L' A).2.map fun p ↦
              (p.1 / (1 - p.2.1 * t) ^ (p.2.2 + 1)) * (1 - w * t)⁻¹).sum =
            ((localPartialFracList L' A).2.map fun p ↦
              (p.1 / (1 - p.2.1 * t) ^ (p.2.2 + 1)) / (1 - w * t)).sum := by
          simp only [div_eq_mul_inv]
        rw [hdiv_eq, hterms₁_eq t ht]
        simp only [List.map_cons, List.sum_cons, zero_add, pow_one]; ring

private lemma hasSum_binom_inv_pow {w t : ℂ} (hw : ‖w‖ ≤ 1) (ht : ‖t‖ < 1) (r : ℕ) :
    HasSum (fun k : ℕ ↦ ((k + r).choose r : ℂ) * w ^ k * t ^ k) (1 / (1 - w * t) ^ (r + 1)) := by
  have hwt : ‖w * t‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans_lt ht
  have hps := Complex.one_div_one_sub_pow_hasFPowerSeriesOnBall_zero r
  have hmem : w * t ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ENNReal.coe_one, eNorm_lt_coe]
    exact hwt
  have hs := hps.hasSum hmem
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq] at hs
  refine hs.congr_fun fun k ↦ ?_
  rw [Nat.add_comm r k, mul_pow]; ring

private lemma hasSum_list_terms {α : Type*} (l : List α) (g : α → ℕ → ℂ) (v : α → ℂ)
    (hg : ∀ a ∈ l, HasSum (g a) (v a)) :
    HasSum (fun k ↦ (l.map fun a ↦ g a k).sum) (l.map v).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hg a List.mem_cons_self).add (ih fun b hb ↦ hg b (List.mem_cons_of_mem a hb))

private lemma hasSum_ite_lt (N : ℕ) (g : ℕ → ℂ) :
    HasSum (fun k : ℕ ↦ if k < N then g k else 0) (∑ k ∈ Finset.range N, g k) := by
  have hsum : (∑ k ∈ Finset.range N, g k) = ∑ k ∈ Finset.range N, (if k < N then g k else 0) :=
    Finset.sum_congr rfl fun k hk ↦
      (ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mp hk)).elim).symm
  rw [hsum]
  exact hasSum_sum_of_ne_finset_zero fun k hk ↦
    ite_eq_right_iff.mpr fun h ↦ (hk (Finset.mem_range.mpr h)).elim

private lemma differentiable_cpow_term_nat (k : ℕ) :
    Differentiable ℂ (fun s : ℂ ↦ ((k : ℂ) + (3 / 2 : ℂ)) ^ (-s)) := by
  have hne : (k : ℂ) + (3 / 2 : ℂ) ≠ 0 := by
    rw [show (k : ℂ) + (3 / 2 : ℂ) = (((k : ℝ) + 3 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  intro s
  exact (differentiableAt_id.neg).const_cpow (.inl hne)

/-- Constructive holomorphic continuation of the `j`-th deck Dirichlet series
`∑' k, deckCoeff P q δ j k * (k + 3/2) ^ (-s)` built directly from `localPartialFracList`
and `OscillatoryDirichlet.oscillatoryDirichletCont`. -/
def resEtaDeckCont (P : ℕ) (q : (ZMod P)ˣ) (δ : ℝ) (j : ℕ) (s : ℂ) : ℂ :=
  let pt := localPartialFracList (deckList P q δ j) (deckPoly P q δ j)
  (∑ k ∈ Finset.range (pt.1.natDegree + 1), pt.1.coeff k * ((k : ℂ) + (3 / 2 : ℂ)) ^ (-s)) +
    (pt.2.map fun p ↦
      p.1 * OscillatoryDirichlet.oscillatoryDirichletCont (p.2.2 + 2)
        (localBinomPoly p.2.2) (3 / 2) p.2.1 s).sum

/-- Constructive holomorphic continuation of the residual-circle equivariant `η` series
`η^{T²}_{P,q}(s; e^{iδ}, 1)` to `{s : ℂ | -1 < s.re}`. -/
def resEtaCont (P : ℕ) (q : (ZMod P)ˣ) (δ : ℝ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.Ico 1 P, resEtaDeckCont P q δ j s

theorem resEtaCont_def (P : ℕ) (q : (ZMod P)ˣ) (δ : ℝ) (s : ℂ) :
    resEtaCont P q δ s = ∑ j ∈ Finset.Ico 1 P, resEtaDeckCont P q δ j s := (rfl)

/-- Specification of the `j`-th constructive deck continuation whenever `1 ≤ j < P` and
`sin(π j / P + δ) ≠ 0`: analyticity on `Re(s) > -1`, `HasSum` agreement on `Re(s) > 6`, and
rational-generating-function evaluation at `s = 0`. -/
theorem resEtaDeckCont_spec {P : ℕ} (hP : Odd P) (hP3 : 3 ≤ P)
    (q : (ZMod P)ˣ) {δ : ℝ} {j : ℕ} (hj1 : 1 ≤ j) (hjP : j < P)
    (hsin : Real.sin (Real.pi * (j : ℝ) / (P : ℝ) + δ) ≠ 0) :
    AnalyticOnNhd ℂ (resEtaDeckCont P q δ j) {s : ℂ | -1 < s.re} ∧
      (∀ s : ℂ, 6 < s.re →
        HasSum (fun k : ℕ ↦ deckCoeff P q δ j k * ((k : ℂ) + (3 / 2 : ℂ)) ^ (-s))
          (resEtaDeckCont P q δ j s)) ∧
      resEtaDeckCont P q δ j 0 =
        (deckPoly P q δ j).eval 1 / ((deckList P q δ j).map fun w ↦ 1 - w).prod := by
  let L := deckList P q δ j
  let A := deckPoly P q δ j
  let pt := localPartialFracList L A
  let qPoly := pt.1
  let terms := pt.2
  have hL : ∀ w ∈ L, ‖w‖ ≤ 1 ∧ w ≠ 1 := deckList_mem_props hP hP3 q hj1 hjP hsin
  obtain ⟨_, hterms_mem, hterms_eq⟩ := localPartialFracList_spec L A
  let g : ℕ → ℂ := fun n ↦
    (if n < qPoly.natDegree + 1 then qPoly.coeff n else 0) +
      (terms.map fun p ↦ p.1 * ((n + p.2.2).choose p.2.2 : ℂ) * p.2.1 ^ n).sum
  have hf_eq : ∀ k : ℕ, deckCoeff P q δ j k = g k := by
    intro k
    have hdiff_hasSum : ∀ t : ℂ, ‖t‖ < 1 →
        HasSum (fun n : ℕ ↦ (deckCoeff P q δ j n - g n) * t ^ n) 0 := by
      intro t ht
      have ht_nz : ∀ w ∈ L, 1 - w * t ≠ 0 := fun w hw heq ↦ by
        have hwt : ‖w * t‖ = 1 := by rw [show w * t = 1 by linear_combination -heq, norm_one]
        have hwt_lt : ‖w * t‖ < 1 := by
          rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hL w hw).1).trans_lt ht
        linarith
      have hq_hs : HasSum
          (fun n : ℕ ↦ (if n < qPoly.natDegree + 1 then qPoly.coeff n else 0) * t ^ n)
          (qPoly.eval t) := by
        rw [Polynomial.eval_eq_sum_range]
        refine (hasSum_ite_lt (qPoly.natDegree + 1) fun n ↦ qPoly.coeff n * t ^ n).congr_fun ?_
        intro n; split_ifs <;> simp
      have hterms_hs : HasSum (fun n : ℕ ↦
            (terms.map fun p ↦ p.1 * ((n + p.2.2).choose p.2.2 : ℂ) * p.2.1 ^ n).sum * t ^ n)
          (terms.map fun p ↦ p.1 / (1 - p.2.1 * t) ^ (p.2.2 + 1)).sum := by
        simp_rw [list_sum_mul]
        refine hasSum_list_terms terms
          (fun p n ↦ p.1 * ((n + p.2.2).choose p.2.2 : ℂ) * p.2.1 ^ n * t ^ n)
          (fun p ↦ p.1 / (1 - p.2.1 * t) ^ (p.2.2 + 1)) fun p hp ↦ ?_
        simpa only [mul_assoc, mul_div_assoc', mul_one] using
          (hasSum_binom_inv_pow (hL p.2.1 (hterms_mem p hp).1).1 ht p.2.2).mul_left p.1
      have hg_hs : HasSum (fun n ↦ g n * t ^ n)
          (A.eval t / (L.map (fun w ↦ 1 - w * t)).prod) := by
        rw [hterms_eq t ht_nz]
        exact (hq_hs.add hterms_hs).congr_fun fun n ↦ by dsimp only [g]; ring
      have hsub := (hasSum_deckCoeff_rational_gf P q δ j ht).sub hg_hs
      rw [sub_self] at hsub
      exact hsub.congr_fun fun n ↦ sub_mul _ _ _
    let p : FormalMultilinearSeries ℂ ℂ ℂ :=
      FormalMultilinearSeries.ofScalars ℂ (fun n ↦ deckCoeff P q δ j n - g n)
    have hfps : HasFPowerSeriesAt (0 : ℂ → ℂ) p 0 := by
      rw [hasFPowerSeriesAt_iff]
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with t ht
      rw [Metric.mem_ball, dist_zero_right] at ht
      simpa [p, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm] using
        hdiff_hasSum t ht
    have hcoeff := congr_fun (congr_arg FormalMultilinearSeries.coeff hfps.eq_zero) k
    simp only [p, FormalMultilinearSeries.coeff_ofScalars] at hcoeff
    have hz : (0 : FormalMultilinearSeries ℂ ℂ ℂ).coeff k = 0 := by
      simp [FormalMultilinearSeries.coeff]
    rw [hz] at hcoeff
    exact sub_eq_zero.mp hcoeff
  let F₀ : ℂ → ℂ := fun s ↦ ∑ k ∈ Finset.range (qPoly.natDegree + 1),
    qPoly.coeff k * ((k : ℂ) + (3 / 2 : ℂ)) ^ (-s)
  let Fterm : ℂ × ℂ × ℕ → ℂ → ℂ := fun p s ↦
    p.1 * OscillatoryDirichlet.oscillatoryDirichletCont (p.2.2 + 2)
      (localBinomPoly p.2.2) (3 / 2) p.2.1 s
  have hfn : resEtaDeckCont P q δ j = fun s ↦ F₀ s + (terms.map fun p ↦ Fterm p s).sum := rfl
  rw [hfn]
  refine ⟨?_, ?_, ?_⟩
  · have hdF₀ : Differentiable ℂ F₀ := fun s ↦
      DifferentiableAt.fun_sum fun k _ ↦
        (differentiableAt_const _).mul (differentiable_cpow_term_nat k s)
    have hF₀ : AnalyticOnNhd ℂ F₀ {s : ℂ | -1 < s.re} :=
      hdF₀.differentiableOn.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
    have hterms_an : AnalyticOnNhd ℂ (fun s ↦ (terms.map fun p ↦ Fterm p s).sum)
        {s : ℂ | -1 < s.re} := by
      have hlist : ∀ ls : List (ℂ × ℂ × ℕ),
          (∀ p ∈ ls, p.2.1 ∈ L ∧ p.2.2 < L.length) →
          AnalyticOnNhd ℂ (fun s ↦ (ls.map fun p ↦ Fterm p s).sum) {s : ℂ | -1 < s.re} := by
        intro ls hls
        induction ls with
        | nil => simp only [List.map_nil, List.sum_nil]; exact analyticOnNhd_const
        | cons p ls ih =>
          simp only [List.map_cons, List.sum_cons]
          have hosc := OscillatoryDirichlet.analyticOnNhd_oscillatoryDirichletCont
            (p.2.2 + 2) (localBinomPoly p.2.2) (x := 3 / 2) (by norm_num)
            (hL p.2.1 (hls p List.mem_cons_self).1).1
          have hdom : {s : ℂ | -1 < s.re} ⊆
              {s : ℂ | ((localBinomPoly p.2.2).natDegree : ℝ) + 1 -
                ((p.2.2 + 2 : ℕ) : ℝ) < s.re} :=
            fun s hs ↦ by
              change -1 < s.re at hs; change _ < s.re
              rw [localBinomPoly_natDegree]; push_cast; linarith
          exact (analyticOnNhd_const.mul (hosc.mono hdom)).add
            (ih fun q hq ↦ hls q (List.mem_cons_of_mem p hq))
      exact hlist terms hterms_mem
    exact hF₀.add hterms_an
  · intro s hs
    have hF₀_hs : HasSum (fun k : ℕ ↦
        (if k < qPoly.natDegree + 1 then qPoly.coeff k else 0) *
          ((k : ℂ) + (3 / 2 : ℂ)) ^ (-s)) (F₀ s) := by
      have h1 : (fun k : ℕ ↦
            (if k < qPoly.natDegree + 1 then qPoly.coeff k else 0) *
              ((k : ℂ) + (3 / 2 : ℂ)) ^ (-s)) =
          fun k : ℕ ↦
            if k < qPoly.natDegree + 1 then qPoly.coeff k * ((k : ℂ) + (3 / 2 : ℂ)) ^ (-s)
            else 0 := by
        ext k; split_ifs <;> simp
      rw [h1]
      exact hasSum_ite_lt (qPoly.natDegree + 1)
        fun k ↦ qPoly.coeff k * ((k : ℂ) + (3 / 2 : ℂ)) ^ (-s)
    have hterms_hs : HasSum (fun k : ℕ ↦
          (terms.map fun p ↦ p.1 * ((k + p.2.2).choose p.2.2 : ℂ) * p.2.1 ^ k).sum *
            ((k : ℂ) + (3 / 2 : ℂ)) ^ (-s))
        (terms.map fun p ↦ Fterm p s).sum := by
      simp_rw [list_sum_mul]
      refine hasSum_list_terms terms
        (fun p k ↦ (p.1 * ((k + p.2.2).choose p.2.2 : ℂ) * p.2.1 ^ k) *
          ((k : ℂ) + (3 / 2 : ℂ)) ^ (-s))
        (fun p ↦ Fterm p s) fun p hp ↦ ?_
      have hp_w := hL p.2.1 (hterms_mem p hp).1
      have hlen : L.length = 4 := deckList_length P q δ j
      have hs_r : ((localBinomPoly p.2.2).natDegree : ℝ) + 1 < s.re := by
        rw [localBinomPoly_natDegree]
        have hle : (p.2.2 : ℝ) + 1 ≤ (L.length : ℝ) := by exact_mod_cast (hterms_mem p hp).2
        rw [hlen] at hle; push_cast at hle; linarith
      refine ((OscillatoryDirichlet.hasSum_oscillatoryDirichletCont (p.2.2 + 2)
        (localBinomPoly p.2.2) (x := 3 / 2) (by norm_num)
        hp_w.1 hp_w.2 hs_r).mul_left p.1).congr_fun fun k ↦ ?_
      rw [localBinomPoly_eval_natCast]; push_cast; ring
    refine (hF₀_hs.add hterms_hs).congr_fun fun k ↦ ?_
    rw [hf_eq k]; dsimp only [g]; ring
  · have h1_nz : ∀ w ∈ L, 1 - w * (1 : ℂ) ≠ 0 := fun w hw ↦ by
      rw [mul_one]; exact sub_ne_zero.mpr (hL w hw).2.symm
    have hev1 := hterms_eq 1 h1_nz
    simp only [mul_one] at hev1
    rw [hev1]
    have hF₀0 : F₀ 0 = qPoly.eval 1 := by
      rw [Polynomial.eval_eq_sum_range]; exact Finset.sum_congr rfl fun k _ ↦ by simp
    have hterms0 : (terms.map fun p ↦ Fterm p 0).sum =
        (terms.map fun p ↦ p.1 / (1 - p.2.1) ^ (p.2.2 + 1)).sum := by
      congr 1; refine List.map_congr_left fun p hp ↦ ?_
      dsimp only [Fterm]
      rw [oscillatoryDirichletCont_localBinomPoly_zero p.2.2 (hL p.2.1 (hterms_mem p hp).1).2]; ring
    dsimp only
    rw [hF₀0, hterms0]

/-- **Analyticity on `{s : ℂ | -1 < s.re}` across any pole-free angle `δ`.** -/
theorem analyticOnNhd_resEtaCont_of_sin_ne_zero {P : ℕ} (hP : Odd P) (hP3 : 3 ≤ P)
    (q : (ZMod P)ˣ) {δ : ℝ}
    (hsin : ∀ j ∈ Finset.Ico 1 P, Real.sin (Real.pi * (j : ℝ) / (P : ℝ) + δ) ≠ 0) :
    AnalyticOnNhd ℂ (resEtaCont P q δ) {s : ℂ | -1 < s.re} := by
  have hfin : ∀ s : Finset ℕ, (∀ j ∈ s, j ∈ Finset.Ico 1 P) →
      AnalyticOnNhd ℂ (fun z ↦ ∑ j ∈ s, resEtaDeckCont P q δ j z) {z : ℂ | -1 < z.re} := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp only [Finset.sum_empty]; exact analyticOnNhd_const
    | @insert j s hj ih =>
      intro hmem
      rw [show (fun z ↦ ∑ i ∈ insert j s, resEtaDeckCont P q δ i z) =
          fun z ↦ resEtaDeckCont P q δ j z + ∑ i ∈ s, resEtaDeckCont P q δ i z by
        ext z; exact Finset.sum_insert hj]
      have hmemj := hmem j (Finset.mem_insert_self j s)
      have hj' := Finset.mem_Ico.mp hmemj
      exact (resEtaDeckCont_spec hP hP3 q hj'.1 hj'.2 (hsin j hmemj)).1.add
        (ih fun i hi ↦ hmem i (Finset.mem_insert_of_mem hi))
  exact hfin (Finset.Ico 1 P) fun _ hj ↦ hj

/-- **Analyticity on `{s : ℂ | -1 < s.re}` on `{δ : ℝ | |δ| < π / P}`.** -/
theorem analyticOnNhd_resEtaCont {P : ℕ} (hP : Odd P) (hP3 : 3 ≤ P)
    (q : (ZMod P)ˣ) {δ : ℝ} (hδ : |δ| < Real.pi / P) :
    AnalyticOnNhd ℂ (resEtaCont P q δ) {s : ℂ | -1 < s.re} :=
  analyticOnNhd_resEtaCont_of_sin_ne_zero hP hP3 q fun _ hj ↦
    sin_shift_ne_zero_of_abs_lt_deck (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2 hδ

/-- **Agreement with the equivariant `η` Dirichlet series for `6 < s.re` (pole-free `δ`).** -/
theorem resEtaCont_hasSum_of_sin_ne_zero {P : ℕ} (hP : Odd P) (hP3 : 3 ≤ P)
    (q : (ZMod P)ˣ) {δ : ℝ}
    (hsin : ∀ j ∈ Finset.Ico 1 P, Real.sin (Real.pi * (j : ℝ) / (P : ℝ) + δ) ≠ 0)
    {s : ℂ} (hs : 6 < s.re) :
    HasSum
      (fun k : ℕ ↦ ((k : ℂ) + (3 / 2 : ℂ)) ^ (-s) *
        spinCharEval (Circle.exp δ) (shellCharDiff P q k))
      (resEtaCont P q δ s) ∧
      resEtaCont P q δ s = t2EtaFun P q (Circle.exp δ) 1 s := by
  have hsum_j : HasSum
      (fun k : ℕ ↦ ∑ j ∈ Finset.Ico 1 P,
        deckCoeff P q δ j k * ((k : ℂ) + (3 / 2 : ℂ)) ^ (-s))
      (∑ j ∈ Finset.Ico 1 P, resEtaDeckCont P q δ j s) :=
    hasSum_sum fun j hj ↦
      (resEtaDeckCont_spec hP hP3 q (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
        (hsin j hj)).2.1 s hs
  have hhs : HasSum
      (fun k : ℕ ↦ ((k : ℂ) + (3 / 2 : ℂ)) ^ (-s) *
        spinCharEval (Circle.exp δ) (shellCharDiff P q k))
      (resEtaCont P q δ s) := by
    rw [resEtaCont]
    refine hsum_j.congr_fun fun k ↦ ?_
    rw [← Finset.sum_mul, sum_deckCoeff_eq_shellCharDiff hP hP3 q δ k]; ring
  have hhs_t2 : HasSum
      (fun k : ℕ ↦ ((k : ℂ) + (3 / 2 : ℂ)) ^ (-s) *
        spinCharEval (Circle.exp δ) (shellCharDiff P q k))
      (t2EtaFun P q (Circle.exp δ) 1 s) := by
    refine (hasSum_t2EtaFun P q (Circle.exp δ) 1 (by linarith)).congr_fun fun k ↦ ?_
    rw [t2BivarEval_u_one, bivarShellCharDiff_substYOne]
  exact ⟨hhs, hhs.unique hhs_t2⟩

/-- **Agreement with the equivariant `η` Dirichlet series for `6 < s.re` (`|δ| < π / P`).** -/
theorem resEtaCont_hasSum {P : ℕ} (hP : Odd P) (hP3 : 3 ≤ P)
    (q : (ZMod P)ˣ) {δ : ℝ} (hδ : |δ| < Real.pi / P) {s : ℂ} (hs : 6 < s.re) :
    HasSum
      (fun k : ℕ ↦ ((k : ℂ) + (3 / 2 : ℂ)) ^ (-s) *
        spinCharEval (Circle.exp δ) (shellCharDiff P q k))
      (resEtaCont P q δ s) ∧
      resEtaCont P q δ s = t2EtaFun P q (Circle.exp δ) 1 s :=
  resEtaCont_hasSum_of_sin_ne_zero hP hP3 q
    (fun _ hj ↦ sin_shift_ne_zero_of_abs_lt_deck
      (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2 hδ)
    hs

/-- **Uniqueness of analytic continuation on `{s : ℂ | -1 < s.re}` (pole-free `δ`).** -/
theorem resEtaCont_unique_of_sin_ne_zero {P : ℕ} (hP : Odd P) (hP3 : 3 ≤ P)
    (q : (ZMod P)ˣ) {δ : ℝ}
    (hsin : ∀ j ∈ Finset.Ico 1 P, Real.sin (Real.pi * (j : ℝ) / (P : ℝ) + δ) ≠ 0)
    {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G {s : ℂ | -1 < s.re}) {σ₁ : ℝ}
    (hG_sum : ∀ s : ℂ, σ₁ < s.re →
      HasSum (fun k : ℕ ↦ ((k : ℂ) + (3 / 2 : ℂ)) ^ (-s) *
        spinCharEval (Circle.exp δ) (shellCharDiff P q k)) (G s)) :
    Set.EqOn G (resEtaCont P q δ) {s : ℂ | -1 < s.re} := by
  refine OscillatoryDirichlet.eqOn_of_hasSum_right_half_plane
    (x := 3 / 2) (σ₀ := -1) (σ₁ := max 6 σ₁)
    (f := fun k ↦ spinCharEval (Circle.exp δ) (shellCharDiff P q k))
    hG (analyticOnNhd_resEtaCont_of_sin_ne_zero hP hP3 q hsin)
    (fun s hs ↦ (hG_sum s ((le_max_right 6 σ₁).trans_lt hs)).congr_fun fun _ ↦ by push_cast; ring)
    (fun s hs ↦ (resEtaCont_hasSum_of_sin_ne_zero hP hP3 q hsin
      ((le_max_left 6 σ₁).trans_lt hs)).1.congr_fun fun _ ↦ by push_cast; ring)

/-- **Uniqueness of analytic continuation on `{s : ℂ | -1 < s.re}` (`|δ| < π / P`).** -/
theorem resEtaCont_unique {P : ℕ} (hP : Odd P) (hP3 : 3 ≤ P)
    (q : (ZMod P)ˣ) {δ : ℝ} (hδ : |δ| < Real.pi / P)
    {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G {s : ℂ | -1 < s.re}) {σ₁ : ℝ}
    (hG_sum : ∀ s : ℂ, σ₁ < s.re →
      HasSum (fun k : ℕ ↦ ((k : ℂ) + (3 / 2 : ℂ)) ^ (-s) *
        spinCharEval (Circle.exp δ) (shellCharDiff P q k)) (G s)) :
    Set.EqOn G (resEtaCont P q δ) {s : ℂ | -1 < s.re} :=
  resEtaCont_unique_of_sin_ne_zero hP hP3 q
    (fun _ hj ↦ sin_shift_ne_zero_of_abs_lt_deck
      (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2 hδ)
    hG hG_sum

/-- **Exact Donnelly-APS finite deck-sum formula at `s = 0` (`§5.2`, pole-free `δ`).** -/
theorem resEtaCont_zero_eq_of_sin_ne_zero {P : ℕ} (hP : Odd P) (hP3 : 3 ≤ P)
    (q : (ZMod P)ˣ) {δ : ℝ}
    (hsin : ∀ j ∈ Finset.Ico 1 P, Real.sin (Real.pi * (j : ℝ) / (P : ℝ) + δ) ≠ 0) :
    resEtaCont P q δ 0 =
      (1 / (2 * (P : ℂ))) *
        ∑ j ∈ Finset.Ico 1 P,
          ((Real.sin (((P + 1 : ℕ) : ℝ) * j * Real.pi / P + δ) *
            Real.sin (((P + 1 : ℕ) : ℝ) * (q.val.val : ℝ) * j * Real.pi / P))⁻¹ : ℂ) := by
  rw [resEtaCont_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_Ico.mp hj
  exact (resEtaDeckCont_spec hP hP3 q hj'.1 hj'.2 (hsin j hj)).2.2.trans
    (deck_zero_term_trig P q δ j)

/-- **Exact Donnelly-APS finite deck-sum formula at `s = 0` (`|δ| < π / P`).** -/
theorem resEtaCont_zero_eq {P : ℕ} (hP : Odd P) (hP3 : 3 ≤ P)
    (q : (ZMod P)ˣ) {δ : ℝ} (hδ : |δ| < Real.pi / P) :
    resEtaCont P q δ 0 =
      (1 / (2 * (P : ℂ))) *
        ∑ j ∈ Finset.Ico 1 P,
          ((Real.sin (((P + 1 : ℕ) : ℝ) * j * Real.pi / P + δ) *
            Real.sin (((P + 1 : ℕ) : ℝ) * (q.val.val : ℝ) * j * Real.pi / P))⁻¹ : ℂ) :=
  resEtaCont_zero_eq_of_sin_ne_zero hP hP3 q fun _ hj ↦
    sin_shift_ne_zero_of_abs_lt_deck (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2 hδ

/-- **Definition (`§5.2`, Odd spin-lift representative `Q(q)`).**
For odd `P` and `q ∈ (ℤ/Pℤ)ˣ`, `spinLiftRep P q` is the unique odd integer in `[1, 2P - 1]`
congruent to `q` modulo `P`: `q.val` if `q.val` is odd, and `q.val + P` if `q.val` is even. -/
def spinLiftRep (P : ℕ) (q : (ZMod P)ˣ) : ℕ :=
  if Odd q.val.val then q.val.val else q.val.val + P

theorem spinLiftRep_def (P : ℕ) (q : (ZMod P)ˣ) :
    spinLiftRep P q = if Odd q.val.val then q.val.val else q.val.val + P := (rfl)

theorem odd_spinLiftRep {P : ℕ} (hP : Odd P) (q : (ZMod P)ˣ) : Odd (spinLiftRep P q) := by
  rw [spinLiftRep_def]
  split_ifs with hq
  · exact hq
  · exact (Nat.not_odd_iff_even.mp hq).add_odd hP

theorem spinLiftRep_bounds {P : ℕ} [NeZero P] (q : (ZMod P)ˣ) :
    1 ≤ spinLiftRep P q ∧ spinLiftRep P q ≤ 2 * P - 1 := by
  have hlt : q.val.val < P := ZMod.val_lt q.val
  have hP_pos : 1 ≤ P := Nat.pos_of_ne_zero (NeZero.ne P)
  rw [spinLiftRep_def]
  split_ifs with hq
  · obtain ⟨t, ht⟩ := hq; omega
  · omega

/-- **Corollary (`lem:donnelly-aps-normalization-factor`, Odd spin-lift `Q(q)` form, pole-free
`δ`).** -/
theorem resEtaCont_zero_eq_spinLiftRep_of_sin_ne_zero {P : ℕ} (hP : Odd P) (hP3 : 3 ≤ P)
    (q : (ZMod P)ˣ) {δ : ℝ}
    (hsin : ∀ j ∈ Finset.Ico 1 P, Real.sin (Real.pi * (j : ℝ) / (P : ℝ) + δ) ≠ 0) :
    resEtaCont P q δ 0 =
      (1 / (2 * (P : ℂ))) *
        ∑ j ∈ Finset.Ico 1 P,
          ((Real.sin ((spinLiftRep P q : ℝ) * (Real.pi * j / P)) *
            Real.sin (Real.pi * j / P + δ))⁻¹ : ℂ) := by
  rw [resEtaCont_zero_eq_of_sin_ne_zero hP hP3 q hsin]
  refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hP0 : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2_pow (m : ℕ) : ((-1 : ℝ) ^ j) ^ (2 * m) = 1 := by
    rw [← pow_mul, mul_comm j (2 * m), mul_assoc 2 m j, pow_mul, neg_one_sq, one_pow]
  have h1 : Real.sin (((P + 1 : ℕ) : ℝ) * j * Real.pi / P + δ) =
      (-1 : ℝ) ^ j * Real.sin (Real.pi * j / P + δ) := by
    rw [show ((P + 1 : ℕ) : ℝ) * j * Real.pi / P + δ =
        (Real.pi * j / P + δ) + (j : ℕ) * Real.pi by push_cast; field_simp; ring,
      Real.sin_add_nat_mul_pi]
  have h2 : Real.sin (((P + 1 : ℕ) : ℝ) * (q.val.val : ℝ) * j * Real.pi / P) =
      (-1 : ℝ) ^ j * Real.sin ((spinLiftRep P q : ℝ) * (Real.pi * j / P)) := by
    rw [show ((P + 1 : ℕ) : ℝ) * (q.val.val : ℝ) * j * Real.pi / P =
        ((q.val.val : ℝ) * (Real.pi * j / P)) + (q.val.val * j : ℕ) * Real.pi by
          push_cast; field_simp; ring,
      Real.sin_add_nat_mul_pi, mul_comm q.val.val j, pow_mul, spinLiftRep_def]
    split_ifs with hq
    · obtain ⟨t, ht⟩ := hq
      rw [show ((-1 : ℝ) ^ j) ^ q.val.val = (-1 : ℝ) ^ j by
        rw [ht, pow_add, pow_one, h2_pow t, one_mul]]
    · obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hq
      rw [show ((-1 : ℝ) ^ j) ^ q.val.val = 1 by rw [ht, ← two_mul, h2_pow t],
        show (((q.val.val + P : ℕ) : ℝ) * (Real.pi * j / P)) =
          ((q.val.val : ℝ) * (Real.pi * j / P)) + (j : ℕ) * Real.pi by push_cast; field_simp,
        Real.sin_add_nat_mul_pi, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hprod : Real.sin (((P + 1 : ℕ) : ℝ) * j * Real.pi / P + δ) *
      Real.sin (((P + 1 : ℕ) : ℝ) * (q.val.val : ℝ) * j * Real.pi / P) =
      Real.sin ((spinLiftRep P q : ℝ) * (Real.pi * j / P)) *
        Real.sin (Real.pi * j / P + δ) := by
    rw [h1, h2]
    calc ((-1 : ℝ) ^ j * Real.sin (Real.pi * j / P + δ)) *
          ((-1 : ℝ) ^ j * Real.sin ((spinLiftRep P q : ℝ) * (Real.pi * j / P)))
        = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) *
            (Real.sin ((spinLiftRep P q : ℝ) * (Real.pi * j / P)) *
              Real.sin (Real.pi * j / P + δ)) := by ring
      _ = Real.sin ((spinLiftRep P q : ℝ) * (Real.pi * j / P)) *
            Real.sin (Real.pi * j / P + δ) := by rw [hsq, one_mul]
  exact_mod_cast congrArg (· ⁻¹) hprod

/-- **Corollary (`lem:donnelly-aps-normalization-factor`, Odd spin-lift `Q(q)` form on
`|δ| < π / P`).** -/
theorem resEtaCont_zero_eq_spinLiftRep {P : ℕ} (hP : Odd P) (hP3 : 3 ≤ P)
    (q : (ZMod P)ˣ) {δ : ℝ} (hδ : |δ| < Real.pi / P) :
    resEtaCont P q δ 0 =
      (1 / (2 * (P : ℂ))) *
        ∑ j ∈ Finset.Ico 1 P,
          ((Real.sin ((spinLiftRep P q : ℝ) * (Real.pi * j / P)) *
            Real.sin (Real.pi * j / P + δ))⁻¹ : ℂ) :=
  resEtaCont_zero_eq_spinLiftRep_of_sin_ne_zero hP hP3 q fun _ hj ↦
    sin_shift_ne_zero_of_abs_lt_deck (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2 hδ

end Papers.arxiv_2606_06403
