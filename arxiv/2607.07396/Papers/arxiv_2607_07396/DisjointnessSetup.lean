module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pachara Sawettamalya, Huacheng Yu,
   "Gap-Majority Lemmas in Communication Complexity", arXiv:2607.07396,
   https://arxiv.org/abs/2607.07396. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2607_07396.IndexingLB

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Set-Disjointness Distributions, Cut-and-Paste, and Coordinate Information Bounds

Supporting definitions and coordinate-level Hellinger / mutual-information bounds for
**Theorem 6.1 (`thm:disj_info_lb`)** of Sawettamalya–Yu,
*Gap-Majority Lemmas in Communication Complexity* (`arXiv:2607.07396`).
-/

open scoped ENNReal BigOperators
open Cslib.Probability.PMF

namespace Papers.arxiv_2607_07396

public section

section DisjointnessLB

open CommProtocol

/-- **Unique Set-Disjointness** (`6-lower_bounds.tex:5-15`): returns `true` (`+1`) iff
`X ∩ Y` is nonempty and `false` (`-1`) iff `X ∩ Y = ∅`. -/
@[expose] def UniqueDisj (k : ℕ) (x y : Finset (Fin k)) : Bool :=
  decide (x ∩ y).Nonempty

/-- `UniqueDisj k x y = true` iff `x ∩ y` is nonempty. -/
theorem uniqueDisj_eq_true_iff {k : ℕ} {x y : Finset (Fin k)} :
    UniqueDisj k x y = true ↔ (x ∩ y).Nonempty := by
  simp [UniqueDisj]

/-- `UniqueDisj k x y = false` iff `x ∩ y = ∅`. -/
theorem uniqueDisj_eq_false_iff {k : ℕ} {x y : Finset (Fin k)} :
    UniqueDisj k x y = false ↔ x ∩ y = ∅ := by
  simp [UniqueDisj, Finset.nonempty_iff_ne_empty]

/-- Bit-vector version of `UniqueDisj k` on `Fin k → Bool`. -/
@[expose] def uniqueDisjVec (k : ℕ) (x y : Fin k → Bool) : Bool :=
  decide (∃ i : Fin k, x i = true ∧ y i = true)

/-- `uniqueDisjVec k x y = true` iff some coordinate is `(true, true)`. -/
theorem uniqueDisjVec_eq_true_iff {k : ℕ} {x y : Fin k → Bool} :
    uniqueDisjVec k x y = true ↔ ∃ i : Fin k, x i = true ∧ y i = true := by
  simp [uniqueDisjVec]

/-- `uniqueDisjVec k x y = false` iff no coordinate is `(true, true)`. -/
theorem uniqueDisjVec_eq_false_iff {k : ℕ} {x y : Fin k → Bool} :
    uniqueDisjVec k x y = false ↔ ∀ i : Fin k, ¬(x i = true ∧ y i = true) := by
  simp [uniqueDisjVec]

/-- Equivalence between `Fin k → Bool × Bool` and `(Fin k → Bool) × (Fin k → Bool)`. -/
private def prodVecEquiv (k : ℕ) : (Fin k → Bool × Bool) ≃ (Fin k → Bool) × (Fin k → Bool) where
  toFun xy := (fun j ↦ (xy j).1, fun j ↦ (xy j).2)
  invFun p j := (p.1 j, p.2 j)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `Fin k → Bool` and `Finset (Fin k)`. -/
@[expose] def vecToFinsetEquiv (k : ℕ) : (Fin k → Bool) ≃ Finset (Fin k) where
  toFun v := Finset.univ.filter fun i ↦ v i = true
  invFun s i := decide (i ∈ s)
  left_inv v := funext fun i ↦ by simp
  right_inv s := by ext i; simp

/-- `UniqueDisj` agrees with `uniqueDisjVec` under `vecToFinsetEquiv`. -/
theorem uniqueDisj_vecToFinsetEquiv (k : ℕ) (x y : Fin k → Bool) :
    UniqueDisj k (vecToFinsetEquiv k x) (vecToFinsetEquiv k y) = uniqueDisjVec k x y := by
  simp only [UniqueDisj, uniqueDisjVec, vecToFinsetEquiv, Equiv.coe_fn_mk]
  refine decide_eq_decide.mpr ?_
  constructor
  · rintro ⟨i, hi⟩
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨i, hi⟩
  · rintro ⟨i, hx, hy⟩
    exact ⟨i, by simp [hx, hy]⟩

/-- Intersection cardinality under `vecToFinsetEquiv`. -/
theorem card_inter_vecToFinsetEquiv (k : ℕ) (x y : Fin k → Bool) :
    (vecToFinsetEquiv k x ∩ vecToFinsetEquiv k y).card =
      (Finset.univ.filter fun i : Fin k ↦ x i = true ∧ y i = true).card := by
  congr 1; ext i; simp [vecToFinsetEquiv]

/-- Conditional distribution on a single coordinate `(X_i, Y_i)` given selector `d : Bool`:
for `d = false`, `X_i = false` and `Y_i ~ Unif(Bool)`; for `d = true`, `Y_i = false` and
`X_i ~ Unif(Bool)`. -/
@[expose] noncomputable def coordDisjCond (d : Bool) : PMF (Bool × Bool) :=
  (uniformOfFintype Bool).map fun u ↦ if d then (u, false) else (false, u)

/-- Marginal 1-coordinate disjoint distribution `ν₀`: `1/2` on `(false, false)`, `1/4` on
`(false, true)`, `1/4` on `(true, false)`. -/
@[expose] noncomputable def coordDisjDist : PMF (Bool × Bool) :=
  (uniformOfFintype Bool).bind coordDisjCond

theorem coordDisjCond_apply_true_true (d : Bool) :
    coordDisjCond d (true, true) = 0 := by
  rw [coordDisjCond, PMF.map_apply]
  exact tsum_eq_zero_iff.mpr fun u ↦ by
    rw [ite_eq_right]; intro h; cases d <;> simp at h

theorem coordDisjDist_apply_true_true :
    coordDisjDist (true, true) = 0 := by
  rw [coordDisjDist, PMF.bind_apply]
  exact tsum_eq_zero_iff.mpr fun d ↦ by simp [coordDisjCond_apply_true_true]

/-- Joint law of `(d, x, y)` for `k` independent coordinates under `μ₀`. -/
@[expose] noncomputable def disjJointZero (k : ℕ) :
    PMF ((Fin k → Bool) × (Fin k → Bool) × (Fin k → Bool)) :=
  (uniformOfFintype (Fin k → Bool)).bind fun d ↦
    (pi fun i : Fin k ↦ coordDisjCond (d i)).map fun xy ↦ (d, fun i ↦ (xy i).1, fun i ↦ (xy i).2)

/-- Disjoint `k`-coordinate distribution `μ₀ = prodPMF coordDisjDist k`. -/
@[expose] noncomputable def disjZeroVec (k : ℕ) : PMF ((Fin k → Bool) × (Fin k → Bool)) :=
  prodPMF coordDisjDist k

/-- Pointwise mass formula for `disjZeroVec k`. -/
theorem disjZeroVec_apply (k : ℕ) (x y : Fin k → Bool) :
    disjZeroVec k (x, y) = ∏ i : Fin k, coordDisjDist (x i, y i) :=
  prodPMF_apply coordDisjDist k x y

/-- The `(x, y)` marginal of `disjJointZero k` equals `disjZeroVec k`. -/
theorem map_snd_disjJointZero (k : ℕ) :
    (disjJointZero k).map Prod.snd = disjZeroVec k := by
  ext ⟨x, y⟩
  have hcoord (i : Fin k) :
      ((uniformOfFintype Bool).bind fun d ↦ coordDisjCond d) (x i, y i) =
        coordDisjDist (x i, y i) := rfl
  rw [disjZeroVec, prodPMF_apply]
  have hstep : (disjJointZero k).map Prod.snd =
      (uniformOfFintype (Fin k → Bool)).bind fun d ↦
        (pi fun i : Fin k ↦ coordDisjCond (d i)).map fun xy ↦
          (fun i ↦ (xy i).1, fun i ↦ (xy i).2) := by
    simp only [disjJointZero, PMF.map_bind, PMF.map_comp]; rfl
  rw [hstep, PMF.bind_apply, tsum_fintype]
  have hmap_apply (d : Fin k → Bool) :
      ((pi fun i : Fin k ↦ coordDisjCond (d i)).map fun xy ↦
          (fun i ↦ (xy i).1, fun i ↦ (xy i).2)) (x, y) =
        ∏ i : Fin k, coordDisjCond (d i) (x i, y i) := by
    change ((pi fun i : Fin k ↦ coordDisjCond (d i)).map (prodVecEquiv k)) (x, y) = _
    rw [map_equiv_apply, pi_apply]; rfl
  simp_rw [hmap_apply, uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.mul_sum]
  have hprod_sum : (∑ d : Fin k → Bool, ∏ i : Fin k, coordDisjCond (d i) (x i, y i)) =
      ∏ i : Fin k, ∑ b : Bool, coordDisjCond b (x i, y i) :=
    (Fintype.prod_sum fun i b ↦ coordDisjCond b (x i, y i)).symm
  have h2k : (2⁻¹ : ℝ≥0∞) ^ k = ∏ _ : Fin k, (2⁻¹ : ℝ≥0∞) := by simp
  rw [hprod_sum, ENNReal.inv_pow, h2k, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [coordDisjDist, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]

/-- Single-intersection distribution `μ₁^{(i)}`: coordinate `i` is `(true, true)`, others are
independent `coordDisjDist`. -/
@[expose] noncomputable def disjOneAtVec (k : ℕ) (i : Fin k) :
    PMF ((Fin k → Bool) × (Fin k → Bool)) :=
  (pi fun j : Fin k ↦ if j = i then PMF.pure (true, true) else coordDisjDist).map
    fun xy ↦ (fun j ↦ (xy j).1, fun j ↦ (xy j).2)

/-- Pointwise mass formula for `disjOneAtVec k i`. -/
theorem disjOneAtVec_apply (k : ℕ) (i : Fin k) (x y : Fin k → Bool) :
    disjOneAtVec k i (x, y) =
      ∏ j : Fin k, (if j = i then PMF.pure (true, true) else coordDisjDist) (x j, y j) := by
  change ((pi fun j : Fin k ↦ if j = i then PMF.pure (true, true) else coordDisjDist).map
    (prodVecEquiv k)) (x, y) = _
  rw [map_equiv_apply, pi_apply]; rfl

/-- Intersecting distribution `μ₁`: uniform choice of unique intersection coordinate `i : Fin k`. -/
@[expose] noncomputable def disjOneVec (k : ℕ) (hk : 1 ≤ k) :
    PMF ((Fin k → Bool) × (Fin k → Bool)) :=
  let _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  (uniformOfFintype (Fin k)).bind (disjOneAtVec k)

/-- Bind expansion of `disjOneVec`. -/
theorem disjOneVec_eq_bind (k : ℕ) (hk : 1 ≤ k) :
    let _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    disjOneVec k hk = (uniformOfFintype (Fin k)).bind (disjOneAtVec k) := rfl

/-- Balanced BYJKS distribution on `Fin k → Bool` (for `k ≥ 1`). -/
@[expose] noncomputable def disjBYJKSVec (k : ℕ) (hk : 1 ≤ k) :
    PMF ((Fin k → Bool) × (Fin k → Bool)) :=
  (uniformOfFintype Bool).bind fun b ↦ if b then disjOneVec k hk else disjZeroVec k

/-- Bind expansion of `disjBYJKSVec`. -/
theorem disjBYJKSVec_eq_bind (k : ℕ) (hk : 1 ≤ k) :
    disjBYJKSVec k hk =
      (uniformOfFintype Bool).bind fun b ↦ if b then disjOneVec k hk else disjZeroVec k := rfl

/-- Balanced 1-coordinate embedded distribution on `Fin k → Bool` (for `1 ≤ k`):
`1/2` on `(0, e₀)` and `1/2` on `(e₀, e₀)`. -/
@[expose] noncomputable def disjSmallVec (k : ℕ) (_hk : 1 ≤ k) :
    PMF ((Fin k → Bool) × (Fin k → Bool)) :=
  (uniformOfFintype Bool).map fun b ↦
    (fun i ↦ if i.val = 0 then b else false, fun i ↦ decide (i.val = 0))

/-- Map expansion of `disjSmallVec`. -/
theorem disjSmallVec_eq_map (k : ℕ) (hk : 1 ≤ k) :
    disjSmallVec k hk = (uniformOfFintype Bool).map fun b ↦
      (fun i ↦ if i.val = 0 then b else false, fun i ↦ decide (i.val = 0)) := rfl

/-- Marginal of `(M, R, A)` produced by running `π` on a deterministic input `(x, y)`. -/
@[expose] noncomputable def outView {X Y A : Type} (π : CommProtocol X Y A) (x : X) (y : Y) :
    PMF (π.Transcript × π.Pub × A) :=
  (π.fullLaw (PMF.pure (x, y))).map fun ω ↦ (π.transcriptOf ω, ω.2.2.1, π.outOf ω)

/-- Map expansion of `outView`. -/
theorem outView_eq_map {X Y A : Type} (π : CommProtocol X Y A) (x : X) (y : Y) :
    outView π x y =
      (π.fullLaw (PMF.pure (x, y))).map fun ω ↦ (π.transcriptOf ω, ω.2.2.1, π.outOf ω) := rfl

/-- Explicit rectangle-factored formula for `outView π x y (m, pub, a)`. -/
theorem outView_apply {X Y A : Type}
    (π : CommProtocol X Y A) (x : X) (y : Y) (m : π.Transcript) (pub : π.Pub) (a : A) :
    outView π x y (m, pub, a) =
      π.pubDist pub * π.aliceWeight m pub x * π.bobWeight m pub a y := by
  classical
  have h1 := π.joint_X_Y_R_M_A_apply (PMF.pure (x, y)) x y pub m a
  simp only [PMF.pure_apply_self, one_mul] at h1
  rw [← h1, outView, PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun ω ↦ ?_
  by_cases hxy : ω.1 = x ∧ ω.2.1 = y
  · rcases hxy with ⟨hx, hy⟩
    by_cases hm : (m, pub, a) = (π.transcriptOf ω, ω.2.2.1, π.outOf ω)
    · have hm' : (x, y, pub, m, a) = (ω.1, ω.2.1, ω.2.2.1, π.transcriptOf ω, π.outOf ω) := by
        simp only [Prod.mk.injEq] at hm ⊢
        exact ⟨hx.symm, hy.symm, hm.2.1, hm.1, hm.2.2⟩
      rw [ite_eq_left hm, ite_eq_left hm']
    · have hm' : (x, y, pub, m, a) ≠ (ω.1, ω.2.1, ω.2.2.1, π.transcriptOf ω, π.outOf ω) := by
        intro h; apply hm
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.2.2.2.1, h.2.2.1, h.2.2.2.2⟩
      rw [ite_eq_right (fun h ↦ absurd h hm), ite_eq_right (fun h ↦ absurd h hm')]
  · have hzero : π.fullLaw (PMF.pure (x, y)) ω = 0 := by
      rw [π.fullLaw_apply]
      have hne : (ω.1, ω.2.1) ≠ (x, y) := fun h ↦ hxy ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      simp [PMF.pure_apply, hne]
    simp [hzero]

/-- Binding `outView π` over `μ` agrees with the `(M, R, A)` marginal of `π.fullLaw μ`. -/
theorem bind_outView_eq_map_fullLaw {X Y A : Type}
    (π : CommProtocol X Y A) (μ : PMF (X × Y)) :
    (μ.bind fun xy ↦ outView π xy.1 xy.2) =
      (π.fullLaw μ).map fun ω ↦ (π.transcriptOf ω, ω.2.2.1, π.outOf ω) := by
  simp only [CommProtocol.fullLaw_eq_bind, outView, PMF.map_bind]
  refine congrArg (PMF.bind μ) (funext fun xy ↦ ?_)
  simp only [PMF.pure_bind]

/-- **Cut-and-paste for product-distributed inputs**: for any two product input laws `μX × μY`
sharing the same `Y` or `X` factor, `h(Π_{X₀, Y₀}, Π_{X₁, Y₁}) = h(Π_{X₀, Y₁}, Π_{X₁, Y₀})`. -/
theorem hellingerDist_cut_and_paste {X Y A : Type} [Finite X] [Finite Y] [Finite A]
    (π : CommProtocol X Y A) (pX₀ pX₁ : PMF X) (pY₀ pY₁ : PMF Y) :
    hellingerDist ((pX₀.bind fun x ↦ pY₀.bind fun y ↦ outView π x y))
        ((pX₁.bind fun x ↦ pY₁.bind fun y ↦ outView π x y)) =
      hellingerDist ((pX₀.bind fun x ↦ pY₁.bind fun y ↦ outView π x y))
        ((pX₁.bind fun x ↦ pY₀.bind fun y ↦ outView π x y)) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let _ := Fintype.ofFinite A
  have hfac (pX : PMF X) (pY : PMF Y) (m : π.Transcript) (pub : π.Pub) (a : A) :
      (pX.bind fun x ↦ pY.bind fun y ↦ outView π x y) (m, pub, a) =
        π.pubDist pub *
          (∑ x : X, pX x * π.aliceWeight m pub x) *
          (∑ y : Y, pY y * π.bobWeight m pub a y) := by
    simp only [PMF.bind_apply, tsum_fintype, outView_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  have hsq : hellingerSq ((pX₀.bind fun x ↦ pY₀.bind fun y ↦ outView π x y))
        ((pX₁.bind fun x ↦ pY₁.bind fun y ↦ outView π x y)) =
      hellingerSq ((pX₀.bind fun x ↦ pY₁.bind fun y ↦ outView π x y))
        ((pX₁.bind fun x ↦ pY₀.bind fun y ↦ outView π x y)) := by
    rw [hellingerSq_eq_one_sub_bhattacharyya, hellingerSq_eq_one_sub_bhattacharyya,
      bhattacharyya_eq_sum, bhattacharyya_eq_sum]
    congr 1
    refine Finset.sum_congr rfl fun ⟨m, pub, a⟩ _ ↦ ?_
    rw [hfac, hfac, hfac, hfac]
    simp only [ENNReal.toReal_mul]
    congr 1; ring
  have h2 : hellingerDist ((pX₀.bind fun x ↦ pY₀.bind fun y ↦ outView π x y))
        ((pX₁.bind fun x ↦ pY₁.bind fun y ↦ outView π x y)) ^ 2 =
      hellingerDist ((pX₀.bind fun x ↦ pY₁.bind fun y ↦ outView π x y))
        ((pX₁.bind fun x ↦ pY₀.bind fun y ↦ outView π x y)) ^ 2 := by
    rw [hellingerDist_sq, hellingerDist_sq]; exact hsq
  exact (sq_eq_sq₀ (hellingerDist_nonneg _ _) (hellingerDist_nonneg _ _)).mp h2

/-- Coordinate-`i` conditional law of `(M, R, A)` when `(X_i, Y_i) = (u, v)` and all other
coordinates follow `coordDisjCond (d j)`. -/
@[expose] noncomputable def coordBlockView {k : ℕ}
    (π : CommProtocol (Fin k → Bool) (Fin k → Bool) Bool)
    (i : Fin k) (d : Fin k → Bool) (u v : Bool) :
    PMF (π.Transcript × π.Pub × Bool) :=
  let pX : PMF (Fin k → Bool) := pi fun j : Fin k ↦
    if j = i then PMF.pure u else (coordDisjCond (d j)).map Prod.fst
  let pY : PMF (Fin k → Bool) := pi fun j : Fin k ↦
    if j = i then PMF.pure v else (coordDisjCond (d j)).map Prod.snd
  pX.bind fun x ↦ pY.bind fun y ↦ outView π x y

/-- `coordBlockView π i d u v` is independent of `d i`. -/
theorem coordBlockView_congr_ne {k : ℕ}
    (π : CommProtocol (Fin k → Bool) (Fin k → Bool) Bool)
    (i : Fin k) {d₁ d₂ : Fin k → Bool} (hd : ∀ j, j ≠ i → d₁ j = d₂ j) (u v : Bool) :
    coordBlockView π i d₁ u v = coordBlockView π i d₂ u v := by
  simp only [coordBlockView]
  congr 1
  · refine congrArg pi (funext fun j ↦ ?_)
    by_cases hji : j = i <;> simp [hji, hd]
  · funext x; congr 1
    refine congrArg pi (funext fun j ↦ ?_)
    by_cases hji : j = i <;> simp [hji, hd]

/-- `coordDisjCond d` is a product distribution `fst × snd`. -/
theorem coordDisjCond_eq_prod (d : Bool) :
    coordDisjCond d = ((coordDisjCond d).map Prod.fst).bind fun x ↦
      ((coordDisjCond d).map Prod.snd).map fun y ↦ (x, y) := by
  ext ⟨x, y⟩
  have h22 : (2 : ℝ≥0∞) * (2⁻¹ * 2⁻¹) = 2⁻¹ := by
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have h11 : (2 : ℝ≥0∞)⁻¹ * (2⁻¹ + 2⁻¹) = 2⁻¹ := by
    rw [ENNReal.inv_two_add_inv_two, mul_one]
  cases d <;> cases x <;> cases y <;>
    simp [coordDisjCond, PMF.bind_apply, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type,
      uniformOfFintype_apply, h22, h11]

/-- For fixed `d : Fin k → Bool`, the product over `j` of `coordDisjCond (d j)` splits as
independent `X` and `Y` product laws. -/
theorem pi_coordDisjCond_eq_prod {k : ℕ} (d : Fin k → Bool) :
    ((pi fun j : Fin k ↦ coordDisjCond (d j)).map fun xy ↦
        (fun j ↦ (xy j).1, fun j ↦ (xy j).2)) =
      (pi fun j : Fin k ↦ (coordDisjCond (d j)).map Prod.fst).bind fun x ↦
        (pi fun j : Fin k ↦ (coordDisjCond (d j)).map Prod.snd).map fun y ↦ (x, y) := by
  ext ⟨x, y⟩
  change ((pi fun j : Fin k ↦ coordDisjCond (d j)).map (prodVecEquiv k)) (x, y) = _
  rw [map_equiv_apply, pi_apply, bind_map_prodMk_apply, pi_apply, pi_apply,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h1 := congrFun (congrArg DFunLike.coe (coordDisjCond_eq_prod (d j))) (x j, y j)
  rw [bind_map_prodMk_apply] at h1
  exact h1

/-- Replacing coordinate `i` with `(u, v)` in `pi (coordDisjCond ∘ d)` equals the `coordBlockView`
distribution. -/
theorem pi_override_bind_outView {k : ℕ}
    (π : CommProtocol (Fin k → Bool) (Fin k → Bool) Bool)
    (i : Fin k) (d : Fin k → Bool) (u v : Bool) :
    ((pi fun j : Fin k ↦ if j = i then PMF.pure (u, v) else coordDisjCond (d j)).bind
      fun xy ↦ outView π (fun j ↦ (xy j).1) (fun j ↦ (xy j).2)) =
    coordBlockView π i d u v := by
  have hdist :
      ((pi fun j : Fin k ↦ if j = i then PMF.pure (u, v) else coordDisjCond (d j)).map
        fun xy ↦ (fun j ↦ (xy j).1, fun j ↦ (xy j).2)) =
      (pi fun j : Fin k ↦ if j = i then PMF.pure u else (coordDisjCond (d j)).map Prod.fst).bind
        fun x ↦
          (pi fun j : Fin k ↦ if j = i then PMF.pure v else (coordDisjCond (d j)).map Prod.snd).map
            fun y ↦ (x, y) := by
    ext ⟨x, y⟩
    change ((pi fun j : Fin k ↦ if j = i then PMF.pure (u, v) else coordDisjCond (d j)).map
      (prodVecEquiv k)) (x, y) = _
    rw [map_equiv_apply, pi_apply, bind_map_prodMk_apply, pi_apply, pi_apply,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, prodVecEquiv, Equiv.coe_fn_symm_mk, PMF.pure_apply]
      by_cases hx : x j = u <;> by_cases hy : y j = v <;> simp [hx, hy]
    · simp only [hji, ↓reduceIte, prodVecEquiv, Equiv.coe_fn_symm_mk]
      have h1 := congrFun (congrArg DFunLike.coe (coordDisjCond_eq_prod (d j))) (x j, y j)
      rw [bind_map_prodMk_apply] at h1
      exact h1
  have h1 : ((pi fun j : Fin k ↦ if j = i then PMF.pure (u, v) else coordDisjCond (d j)).bind
      fun xy ↦ outView π (fun j ↦ (xy j).1) (fun j ↦ (xy j).2)) =
      (((pi fun j : Fin k ↦ if j = i then PMF.pure (u, v) else coordDisjCond (d j)).map
        fun xy ↦ (fun j ↦ (xy j).1, fun j ↦ (xy j).2)).bind fun xy ↦ outView π xy.1 xy.2) := by
    rw [PMF.bind_map]; rfl
  rw [h1, hdist]
  simp only [coordBlockView, PMF.bind_bind, PMF.bind_map]
  rfl

/-- Cut-and-paste + triangle inequality on the 3-way mixture vs `(true, true)` at coordinate `i`:
`h²(½ P00 + ¼ P01 + ¼ P10, P11) ≤ (7/2) (h²(P00, P01) + h²(P00, P10))`. -/
theorem hellingerSq_disj_coord_le {k : ℕ}
    (π : CommProtocol (Fin k → Bool) (Fin k → Bool) Bool)
    (i : Fin k) (d : Fin k → Bool) :
    hellingerSq
        ((uniformOfFintype Bool).bind fun b ↦
          (uniformOfFintype Bool).bind fun u ↦
            if b then coordBlockView π i d u false else coordBlockView π i d false u)
        (coordBlockView π i d true true) ≤
      (7 / 2 : ℝ) * (hellingerSq (coordBlockView π i d false false)
            (coordBlockView π i d false true) +
          hellingerSq (coordBlockView π i d false false)
            (coordBlockView π i d true false)) := by
  let P00 := coordBlockView π i d false false
  let P01 := coordBlockView π i d false true
  let P10 := coordBlockView π i d true false
  let P11 := coordBlockView π i d true true
  have hcp : hellingerDist P00 P11 = hellingerDist P01 P10 :=
    hellingerDist_cut_and_paste π _ _ _ _
  have h00_11 : hellingerDist P00 P11 ≤ hellingerDist P00 P01 + hellingerDist P00 P10 := by
    rw [hcp]
    calc hellingerDist P01 P10
        ≤ hellingerDist P01 P00 + hellingerDist P00 P10 := hellingerDist_triangle _ _ _
      _ = hellingerDist P00 P01 + hellingerDist P00 P10 := by rw [hellingerDist_comm P01 P00]
  have h01_11 : hellingerDist P01 P11 ≤ 2 * hellingerDist P00 P01 + hellingerDist P00 P10 := by
    calc hellingerDist P01 P11
        ≤ hellingerDist P01 P00 + hellingerDist P00 P11 := hellingerDist_triangle _ _ _
      _ = hellingerDist P00 P01 + hellingerDist P00 P11 := by rw [hellingerDist_comm P01 P00]
      _ ≤ 2 * hellingerDist P00 P01 + hellingerDist P00 P10 := by linarith
  have h10_11 : hellingerDist P10 P11 ≤ hellingerDist P00 P01 + 2 * hellingerDist P00 P10 := by
    calc hellingerDist P10 P11
        ≤ hellingerDist P10 P00 + hellingerDist P00 P11 := hellingerDist_triangle _ _ _
      _ = hellingerDist P00 P10 + hellingerDist P00 P11 := by rw [hellingerDist_comm P10 P00]
      _ ≤ hellingerDist P00 P01 + 2 * hellingerDist P00 P10 := by linarith
  have hsq00 : hellingerSq P00 P11 ≤ 2 * (hellingerSq P00 P01 + hellingerSq P00 P10) := by
    have h := pow_le_pow_left₀ (hellingerDist_nonneg _ _) h00_11 2
    rw [hellingerDist_sq] at h
    nlinarith [sq_nonneg (hellingerDist P00 P01 - hellingerDist P00 P10),
      hellingerDist_sq P00 P01, hellingerDist_sq P00 P10]
  have hsq01 : hellingerSq P01 P11 ≤ 5 * (hellingerSq P00 P01 + hellingerSq P00 P10) := by
    have h := pow_le_pow_left₀ (hellingerDist_nonneg _ _) h01_11 2
    rw [hellingerDist_sq] at h
    nlinarith [sq_nonneg (hellingerDist P00 P01 - 2 * hellingerDist P00 P10),
      hellingerDist_sq P00 P01, hellingerDist_sq P00 P10]
  have hsq10 : hellingerSq P10 P11 ≤ 5 * (hellingerSq P00 P01 + hellingerSq P00 P10) := by
    have h := pow_le_pow_left₀ (hellingerDist_nonneg _ _) h10_11 2
    rw [hellingerDist_sq] at h
    nlinarith [sq_nonneg (2 * hellingerDist P00 P01 - hellingerDist P00 P10),
      hellingerDist_sq P00 P01, hellingerDist_sq P00 P10]
  let mix : PMF (π.Transcript × π.Pub × Bool) :=
    (uniformOfFintype Bool).bind fun b ↦
      (uniformOfFintype Bool).bind fun u ↦
        if b then coordBlockView π i d u false else coordBlockView π i d false u
  have hconst : P11 = (uniformOfFintype Bool).bind fun _ ↦
      (uniformOfFintype Bool).bind fun _ ↦ P11 := by
    simp [PMF.bind_const]
  have hconv : hellingerSq mix P11 ≤
      (1 / 2 : ℝ) * hellingerSq P00 P11 + (1 / 4 : ℝ) * hellingerSq P01 P11 +
        (1 / 4 : ℝ) * hellingerSq P10 P11 := by
    have h1 := hellingerSq_bind_le_sum (uniformOfFintype Bool)
      (fun b ↦ (uniformOfFintype Bool).bind fun u ↦
        if b then coordBlockView π i d u false else coordBlockView π i d false u)
      (fun _ ↦ (uniformOfFintype Bool).bind fun _ ↦ P11)
    rw [← hconst] at h1
    rw [tsum_fintype, Fintype.sum_bool] at h1
    simp only [uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat] at h1
    have h2f := hellingerSq_bind_le_sum (uniformOfFintype Bool)
      (fun u ↦ coordBlockView π i d false u) (fun _ ↦ P11)
    rw [tsum_fintype, Fintype.sum_bool] at h2f
    simp only [uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat] at h2f
    have h2t := hellingerSq_bind_le_sum (uniformOfFintype Bool)
      (fun u ↦ coordBlockView π i d u false) (fun _ ↦ P11)
    rw [tsum_fintype, Fintype.sum_bool] at h2t
    simp only [uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat] at h2t
    simp only [↓reduceIte, Bool.false_eq_true] at h1
    linarith
  linarith

/-- Coordinate-`i` Hellinger bound between `μ₀` and `μ₁^{(i)}` averaged over selectors
`d : Fin k → Bool`. -/
theorem disjBYJKSVec_coord_hell_le {k : ℕ}
    (π : CommProtocol (Fin k → Bool) (Fin k → Bool) Bool) (i : Fin k) :
    hellingerSq ((disjZeroVec k).bind fun xy ↦ outView π xy.1 xy.2)
        ((disjOneAtVec k i).bind fun xy ↦ outView π xy.1 xy.2) ≤
      (7 / 2 : ℝ) * ∑ d : Fin k → Bool,
        ((uniformOfFintype (Fin k → Bool) d).toReal *
          (hellingerSq (coordBlockView π i d false false) (coordBlockView π i d false true) +
            hellingerSq (coordBlockView π i d false false) (coordBlockView π i d true false))) := by
  classical
  let P0 := (disjZeroVec k).bind fun xy ↦ outView π xy.1 xy.2
  have hP0_d : P0 = (uniformOfFintype (Fin k → Bool)).bind fun d ↦
      (uniformOfFintype Bool).bind fun b ↦
        (uniformOfFintype Bool).bind fun u ↦
          if b then coordBlockView π i d u false else coordBlockView π i d false u := by
    have hstep1 : P0 = (uniformOfFintype (Fin k → Bool)).bind fun d ↦
        (pi fun j : Fin k ↦ if j = i then coordDisjDist else coordDisjCond (d j)).bind
          fun xy ↦ outView π (fun j ↦ (xy j).1) (fun j ↦ (xy j).2) := by
      have hmarg : disjZeroVec k = (uniformOfFintype (Fin k → Bool)).bind fun d ↦
          (pi fun j : Fin k ↦ if j = i then coordDisjDist else coordDisjCond (d j)).map
            fun xy ↦ (fun j ↦ (xy j).1, fun j ↦ (xy j).2) := by
        ext ⟨x, y⟩
        rw [disjZeroVec, prodPMF_apply, PMF.bind_apply, tsum_fintype]
        have hma (d : Fin k → Bool) :
            ((pi fun j : Fin k ↦ if j = i then coordDisjDist else coordDisjCond (d j)).map
              fun xy ↦ (fun j ↦ (xy j).1, fun j ↦ (xy j).2)) (x, y) =
              ∏ j : Fin k, if j = i then coordDisjDist (x j, y j)
                else coordDisjCond (d j) (x j, y j) := by
          change ((pi fun j : Fin k ↦ if j = i then coordDisjDist else coordDisjCond (d j)).map
            (prodVecEquiv k)) (x, y) = _
          rw [map_equiv_apply, pi_apply]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          split_ifs <;> rfl
        simp_rw [hma, uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        have h2k : (2⁻¹ : ℝ≥0∞) ^ k = ∏ _ : Fin k, (2⁻¹ : ℝ≥0∞) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← Finset.mul_sum,
          ← Fintype.prod_sum (fun j b ↦ if j = i then coordDisjDist (x j, y j)
            else coordDisjCond b (x j, y j)),
          ENNReal.inv_pow, h2k, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hji : j = i
        · simp only [hji, ↓reduceIte, Fintype.sum_bool]
          rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
            one_mul]
        · simp only [hji, ↓reduceIte]
          rw [coordDisjDist, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp [uniformOfFintype_apply]
      rw [show P0 = (disjZeroVec k).bind fun xy ↦ outView π xy.1 xy.2 from rfl, hmarg,
        PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun d ↦ ?_)
      rw [PMF.bind_map]; rfl
    rw [hstep1]
    refine congrArg (PMF.bind _) (funext fun d ↦ ?_)
    have hpi_split : (pi fun j : Fin k ↦ if j = i then coordDisjDist else coordDisjCond (d j)) =
        (uniformOfFintype Bool).bind fun b ↦
          (uniformOfFintype Bool).bind fun u ↦
            pi fun j : Fin k ↦
              if j = i then PMF.pure (if b then (u, false) else (false, u))
              else coordDisjCond (d j) := by
      ext xy
      rw [pi_apply, PMF.bind_apply, tsum_fintype]
      simp_rw [PMF.bind_apply, tsum_fintype, pi_apply]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hfac (b u : Bool) :
          (∏ j : Fin k, (if j = i then PMF.pure (if b then (u, false) else (false, u))
            else coordDisjCond (d j)) (xy j)) =
          (PMF.pure (if b then (u, false) else (false, u)) (xy i)) *
            ∏ j ∈ Finset.univ.erase i, coordDisjCond (d j) (xy j) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ by
          simp [(Finset.mem_erase.mp hj).1]
      simp_rw [hfac, ← mul_assoc, ← Finset.sum_mul]
      simp_rw [← mul_assoc, ← Finset.sum_mul]
      congr 1
      · simp only [↓reduceIte, coordDisjDist, coordDisjCond, PMF.bind_apply, PMF.map_apply,
          tsum_fintype, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        simp only [PMF.pure_apply]
        by_cases h : xy i = (if b then (u, false) else (false, u))
        · simp [h]
        · simp [h]
      · refine Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
    rw [hpi_split, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun b ↦ ?_)
    rw [PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun u ↦ ?_)
    cases b <;> simpa using pi_override_bind_outView π i d _ _
  have hP1_d : ((disjOneAtVec k i).bind fun xy ↦ outView π xy.1 xy.2) =
      (uniformOfFintype (Fin k → Bool)).bind fun d ↦ coordBlockView π i d true true := by
    have hmarg : disjOneAtVec k i = (uniformOfFintype (Fin k → Bool)).bind fun d ↦
        (pi fun j : Fin k ↦ if j = i then PMF.pure (true, true) else coordDisjCond (d j)).map
          fun xy ↦ (fun j ↦ (xy j).1, fun j ↦ (xy j).2) := by
      ext ⟨x, y⟩
      change ((pi fun j : Fin k ↦ if j = i then PMF.pure (true, true) else coordDisjDist).map
        (prodVecEquiv k)) (x, y) = _
      rw [map_equiv_apply, pi_apply, PMF.bind_apply, tsum_fintype]
      have hma (d : Fin k → Bool) :
          ((pi fun j : Fin k ↦ if j = i then PMF.pure (true, true) else coordDisjCond (d j)).map
            fun xy ↦ (fun j ↦ (xy j).1, fun j ↦ (xy j).2)) (x, y) =
            ∏ j : Fin k, if j = i then PMF.pure (true, true) (x j, y j)
              else coordDisjCond (d j) (x j, y j) := by
        change ((pi fun j : Fin k ↦
          if j = i then PMF.pure (true, true) else coordDisjCond (d j)).map (prodVecEquiv k))
          (x, y) = _
        rw [map_equiv_apply, pi_apply]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        split_ifs <;> rfl
      simp_rw [hma, uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      have h2k : (2⁻¹ : ℝ≥0∞) ^ k = ∏ _ : Fin k, (2⁻¹ : ℝ≥0∞) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← Finset.mul_sum,
        ← Fintype.prod_sum (fun j b ↦ if j = i then PMF.pure (true, true) (x j, y j)
          else coordDisjCond b (x j, y j)),
        ENNReal.inv_pow, h2k, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i
      · simp only [hji, ↓reduceIte, Fintype.sum_bool, prodVecEquiv, Equiv.coe_fn_symm_mk]
        rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
          one_mul]
      · simp only [hji, ↓reduceIte, prodVecEquiv, Equiv.coe_fn_symm_mk]
        rw [coordDisjDist, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp [uniformOfFintype_apply]
    rw [hmarg, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun d ↦ ?_)
    rw [PMF.bind_map]
    exact pi_override_bind_outView π i d true true
  rw [show ((disjZeroVec k).bind fun xy ↦ outView π xy.1 xy.2) = P0 from rfl, hP0_d, hP1_d]
  have hconv := hellingerSq_bind_le_sum (uniformOfFintype (Fin k → Bool))
    (fun d ↦ (uniformOfFintype Bool).bind fun b ↦
      (uniformOfFintype Bool).bind fun u ↦
        if b then coordBlockView π i d u false else coordBlockView π i d false u)
    (fun d ↦ coordBlockView π i d true true)
  rw [tsum_fintype] at hconv
  refine hconv.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  have hle := hellingerSq_disj_coord_le π i d
  have hw : 0 ≤ (uniformOfFintype (Fin k → Bool) d).toReal := ENNReal.toReal_nonneg
  nlinarith

/-- Product law conditioned on selector vector `d : Fin k → Bool`. -/
@[expose] noncomputable def disjSelectorLaw {k : ℕ} (d : Fin k → Bool) :
    PMF ((Fin k → Bool) × (Fin k → Bool)) :=
  (pi fun j : Fin k ↦ coordDisjCond (d j)).map fun xy ↦ (fun j ↦ (xy j).1, fun j ↦ (xy j).2)

/-- Uniform mixture of `disjSelectorLaw d` over selectors `d` equals `disjZeroVec k`. -/
theorem bind_disjSelectorLaw_eq_disjZeroVec (k : ℕ) :
    (uniformOfFintype (Fin k → Bool)).bind disjSelectorLaw = disjZeroVec k := by
  rw [← map_snd_disjJointZero k]
  simp only [disjJointZero, PMF.map_bind, PMF.map_comp]
  rfl

/-- Per-selector coordinate Hellinger sum bounded by `π.infoCost (disjSelectorLaw d) + 2`. -/
theorem disjBYJKSVec_MI_of_selector {k : ℕ}
    (π : CommProtocol (Fin k → Bool) (Fin k → Bool) Bool) (d : Fin k → Bool) :
    (1 / 2 : ℝ) * ∑ i : Fin k,
        (if d i then hellingerSq (coordBlockView π i d false false)
            (coordBlockView π i d true false)
          else hellingerSq (coordBlockView π i d false false)
            (coordBlockView π i d false true)) ≤
      π.infoCost (disjSelectorLaw d) + 2 := by
  classical
  let μd : (Fin k → Bool) → PMF ((Fin k → Bool) × (Fin k → Bool)) := disjSelectorLaw
  let π' := π.appendOut
  have hIC' : π'.infoCost (μd d) ≤ π.infoCost (μd d) + 2 := by
    have h := π.infoCost_appendOut_le (μd d)
    have h2 : Real.logb 2 (Fintype.card Bool : ℝ) = 1 := by
      rw [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]
    linarith
  have hExt : π'.infoCost (μd d) = π'.externalInfoCost (μd d) := by
    refine infoCost_eq_externalInfoCost π' (μd d) ?_
    have hprod : μd d = (pi fun j : Fin k ↦ (coordDisjCond (d j)).map Prod.fst).bind fun x ↦
        (pi fun j : Fin k ↦ (coordDisjCond (d j)).map Prod.snd).map fun y ↦ (x, y) :=
      pi_coordDisjCond_eq_prod d
    rw [hprod]
    exact mutualInfo_bind_map_prodMk _ _
  set νd := π.fullLaw (μd d)
  have hExt_eq : π'.externalInfoCost (μd d) =
      condMutualInfo (νd.map fun ω ↦
        (ω.2.2.1, (fun j : Fin k ↦ (ω.1 j, ω.2.1 j)), (π.transcriptOf ω, π.outOf ω))) := by
    rw [externalInfoCost]
    let eZ : (Fin k → Bool) × (Fin k → Bool) ≃ (Fin k → Bool × Bool) :=
      { toFun := fun p j ↦ (p.1 j, p.2 j)
        invFun := fun xy ↦ (fun j ↦ (xy j).1, fun j ↦ (xy j).2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [condMutualInfo_map_congr (π'.fullLaw (μd d)) (fun ω ↦ ω.2.2.1) (fun ω ↦ (ω.1, ω.2.1))
      (π.packExtTranscript_injective Bool) (T := fun ω : π.Outcome ↦ (π.transcriptOf ω, π.outOf ω))
      (T' := π'.transcriptOf) (fun ω _ ↦ π.transcriptOf_appendOut ω)]
    change condMutualInfo (νd.map fun ω ↦ (ω.2.2.1, (ω.1, ω.2.1), (π.transcriptOf ω, π.outOf ω))) =
      _
    rw [condMutualInfo_map_symm,
      ← condMutualInfo_map_congr νd (fun ω ↦ ω.2.2.1) (fun ω ↦ (π.transcriptOf ω, π.outOf ω))
        eZ.injective (T := fun ω ↦ (ω.1, ω.2.1)) (T' := fun ω j ↦ (ω.1 j, ω.2.1 j))
        (fun _ _ ↦ rfl),
      condMutualInfo_map_symm]
  have hsuper : ∑ i : Fin k, condMutualInfo (νd.map fun ω ↦
        (ω.2.2.1, (ω.1 i, ω.2.1 i), (π.transcriptOf ω, π.outOf ω))) ≤
      condMutualInfo (νd.map fun ω ↦
        (ω.2.2.1, (fun j : Fin k ↦ (ω.1 j, ω.2.1 j)), (π.transcriptOf ω, π.outOf ω))) := by
    refine sum_condMutualInfo_le_pi νd (fun ω ↦ ω.2.2.1) (fun ω j ↦ (ω.1 j, ω.2.1 j))
      (fun ω ↦ (π.transcriptOf ω, π.outOf ω)) fun i ↦ ?_
    refine condMutualInfo_eq_zero_of_apply_eq_mul _
      (fun r z ↦ π.pubDist r * coordDisjCond (d i) z)
      (fun _ prev ↦ ∏ j : {j : Fin k // j < i}, coordDisjCond (d j.1) (prev j.1 j.2))
      fun r zi prev ↦ ?_
    have hmarg : (νd.map fun ω ↦
          (ω.2.2.1, (ω.1 i, ω.2.1 i), fun (j : Fin k) (_ : j < i) ↦ (ω.1 j, ω.2.1 j))) =
        (pi fun j : Fin k ↦ coordDisjCond (d j)).bind fun xy ↦
          π.pubDist.map fun r' ↦ (r', xy i, fun (j : Fin k) (_ : j < i) ↦ xy j) := by
      have h1 := CommProtocol.map_fullLaw_of_inputs_pub π (μd d)
        (fun x y r' ↦ (r', (x i, y i), fun (j : Fin k) (_ : j < i) ↦ (x j, y j)))
      dsimp only [νd, μd, disjSelectorLaw] at h1 ⊢
      rw [PMF.bind_map] at h1
      exact h1
    rw [hmarg, PMF.bind_apply, tsum_fintype]
    have hpub_m (xy : Fin k → Bool × Bool) :
        (π.pubDist.map fun r' ↦ (r', xy i, fun (j : Fin k) (_ : j < i) ↦ xy j)) (r, zi, prev) =
        if xy i = zi ∧ (∀ j (hj : j < i), xy j = prev j hj) then π.pubDist r else 0 := by
      rw [PMF.map_apply, tsum_fintype]
      by_cases hcond : xy i = zi ∧ (∀ j (hj : j < i), xy j = prev j hj)
      · rw [ite_eq_left hcond, Finset.sum_eq_single r]
        · simp only [Prod.mk.injEq, true_and, hcond.1]
          rw [ite_eq_left (funext fun j ↦ funext fun hj ↦ (hcond.2 j hj).symm)]
        · intro r' _ hr'
          rw [ite_eq_right]; intro h; exact hr' (congrArg Prod.fst h).symm
        · intro h; exact absurd (Finset.mem_univ r) h
      · rw [ite_eq_right (fun h ↦ absurd h hcond)]
        refine Finset.sum_eq_zero fun r' _ ↦ ?_
        rw [ite_eq_right]; intro h
        apply hcond
        have h1 := congrArg (fun t ↦ t.2.1) h
        have h2 := congrArg (fun t ↦ t.2.2) h
        exact ⟨h1.symm, fun j hj ↦ (congrFun (congrFun h2 j) hj).symm⟩
    simp_rw [hpub_m, mul_ite, mul_zero, pi_apply]
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hsum_filt : ∑ xy ∈ Finset.univ.filter (fun xy : Fin k → Bool × Bool ↦
          xy i = zi ∧ ∀ j (hj : j < i), xy j = prev j hj),
          ∏ j : Fin k, coordDisjCond (d j) (xy j) =
        coordDisjCond (d i) zi *
          ∏ j : {j : Fin k // j < i}, coordDisjCond (d j.1) (prev j.1 j.2) := by
      have hF : (∑ xy : Fin k → Bool × Bool,
          ∏ j : Fin k,
            if hji : j = i then (if xy j = zi then coordDisjCond (d j) (xy j) else 0)
            else if hlt : j < i then (if xy j = prev j hlt then coordDisjCond (d j) (xy j) else 0)
            else coordDisjCond (d j) (xy j)) =
          ∏ j : Fin k, ∑ z : Bool × Bool,
            if hji : j = i then (if z = zi then coordDisjCond (d j) z else 0)
            else if hlt : j < i then (if z = prev j hlt then coordDisjCond (d j) z else 0)
            else coordDisjCond (d j) z :=
        (Fintype.prod_sum fun (j : Fin k) (z : Bool × Bool) ↦
          if hji : j = i then (if z = zi then coordDisjCond (d j) z else 0)
          else if hlt : j < i then (if z = prev j hlt then coordDisjCond (d j) z else 0)
          else coordDisjCond (d j) z).symm
      have hlhs : (∑ xy ∈ Finset.univ.filter (fun xy : Fin k → Bool × Bool ↦
            xy i = zi ∧ ∀ j (hj : j < i), xy j = prev j hj),
            ∏ j : Fin k, coordDisjCond (d j) (xy j)) =
          ∑ xy : Fin k → Bool × Bool,
            ∏ j : Fin k,
              if hji : j = i then (if xy j = zi then coordDisjCond (d j) (xy j) else 0)
              else if hlt : j < i then (if xy j = prev j hlt then coordDisjCond (d j) (xy j) else 0)
              else coordDisjCond (d j) (xy j) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun xy _ ↦ ?_
        by_cases hc : xy i = zi ∧ ∀ j (hj : j < i), xy j = prev j hj
        · rw [ite_eq_left hc]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          by_cases hji : j = i
          · subst hji; simp [hc.1]
          · by_cases hlt : j < i
            · simp [hji, hlt, hc.2 j hlt]
            · simp [hji, hlt]
        · rw [ite_eq_right (fun h ↦ absurd h hc)]
          symm
          by_cases h1 : xy i = zi
          · have : ∃ j, ∃ hj : j < i, xy j ≠ prev j hj := by
              by_contra hall; push Not at hall; exact hc ⟨h1, hall⟩
            rcases this with ⟨j, hj, hne⟩
            refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
            have hji : j ≠ i := ne_of_lt hj
            simp [hji, hj, hne]
          · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h1])
      rw [hlhs, hF]
      have hterm (j : Fin k) :
          (∑ z : Bool × Bool,
            if hji : j = i then (if z = zi then coordDisjCond (d j) z else 0)
            else if hlt : j < i then (if z = prev j hlt then coordDisjCond (d j) z else 0)
            else coordDisjCond (d j) z) =
          if hji : j = i then coordDisjCond (d i) zi
          else if hlt : j < i then coordDisjCond (d j) (prev j hlt)
          else 1 := by
        by_cases hji : j = i
        · subst hji; simp
        · by_cases hlt : j < i
          · simp [hji, hlt]
          · simp only [hji, hlt, ↓reduceDIte]
            exact (tsum_fintype _).symm.trans (PMF.tsum_coe _)
      simp_rw [hterm]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceDIte]
      congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i) (fun j : Fin k ↦ j < i)]
      have hgt1 : ∏ j ∈ (Finset.univ.erase i).filter (fun j : Fin k ↦ ¬j < i),
          (if hji : j = i then coordDisjCond (d i) zi
            else if hlt : j < i then coordDisjCond (d j) (prev j hlt) else 1) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have h1 := Finset.mem_filter.mp hj
          simp [(Finset.mem_erase.mp h1.1).1, h1.2]
      rw [hgt1, mul_one]
      refine Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨ne_of_lt hj, Finset.mem_univ j⟩, hj⟩, rfl⟩)
        (fun j hj ↦ by
          have h1 := Finset.mem_filter.mp hj
          simp [(Finset.mem_erase.mp h1.1).1, h1.2])
    rw [hsum_filt]; ring
  have hcoord_mi (i : Fin k) :
      (1 / 2 : ℝ) * (if d i then hellingerSq (coordBlockView π i d false false)
          (coordBlockView π i d true false)
        else hellingerSq (coordBlockView π i d false false)
          (coordBlockView π i d false true)) ≤
      condMutualInfo (νd.map fun ω ↦
        (ω.2.2.1, (ω.1 i, ω.2.1 i), (π.transcriptOf ω, π.outOf ω))) := by
    let p₀ := coordBlockView π i d false false
    let p₁ := if d i then coordBlockView π i d true false else coordBlockView π i d false true
    have hhell := half_hellingerSq_le_mutualInfo_bool p₀ p₁
    have hMI_eq : mutualInfo ((uniformOfFintype Bool).bind fun u ↦
          (if u then p₁ else p₀).map fun t ↦ (u, t)) =
        condMutualInfo (νd.map fun ω ↦
          (ω.2.2.1, (ω.1 i, ω.2.1 i), (π.transcriptOf ω, π.outOf ω))) := by
      let J := (uniformOfFintype Bool).bind fun u ↦
        (if u then p₁ else p₀).map fun t ↦ (u, t)
      have hJ_law : J = νd.map fun ω ↦
          (if d i then ω.1 i else ω.2.1 i, (π.transcriptOf ω, ω.2.2.1, π.outOf ω)) := by
        have h1 : (νd.map fun ω ↦
            (if d i then ω.1 i else ω.2.1 i, (π.transcriptOf ω, ω.2.2.1, π.outOf ω))) =
            (μd d).bind fun xy ↦ (outView π xy.1 xy.2).map fun t ↦
              (if d i then xy.1 i else xy.2 i, t) := by
          simp only [νd, CommProtocol.fullLaw_eq_bind, outView, PMF.map_bind]
          refine congrArg (PMF.bind (μd d)) (funext fun xy ↦ ?_)
          simp only [PMF.pure_bind, PMF.map_comp]; rfl
        rw [h1]
        have hμ_split : μd d = (uniformOfFintype Bool).bind fun u ↦
            (pi fun j : Fin k ↦
              if j = i then PMF.pure (if d i then (u, false) else (false, u))
              else coordDisjCond (d j)).map fun xy ↦ (fun j ↦ (xy j).1, fun j ↦ (xy j).2) := by
          ext ⟨x, y⟩
          change ((pi fun j : Fin k ↦ coordDisjCond (d j)).map (prodVecEquiv k)) (x, y) = _
          rw [map_equiv_apply, pi_apply, PMF.bind_apply, tsum_fintype]
          have hma (u : Bool) :
              ((pi fun j : Fin k ↦
                if j = i then PMF.pure (if d i then (u, false) else (false, u))
                else coordDisjCond (d j)).map fun xy ↦ (fun j ↦ (xy j).1, fun j ↦ (xy j).2))
                (x, y) =
              (PMF.pure (if d i then (u, false) else (false, u)) (x i, y i)) *
                ∏ j ∈ Finset.univ.erase i, coordDisjCond (d j) (x j, y j) := by
            change ((pi fun j : Fin k ↦
              if j = i then PMF.pure (if d i then (u, false) else (false, u))
              else coordDisjCond (d j)).map (prodVecEquiv k)) (x, y) = _
            rw [map_equiv_apply, pi_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
            simp only [↓reduceIte, prodVecEquiv, Equiv.coe_fn_symm_mk]
            congr 1
            exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
          simp_rw [hma, ← mul_assoc, ← Finset.sum_mul]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          congr 1
          simp only [coordDisjCond, PMF.map_apply, tsum_fintype, PMF.pure_apply, prodVecEquiv,
            Equiv.coe_fn_symm_mk]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases h : (x i, y i) = (if d i then (u, false) else (false, u))
          · simp [h]
          · simp [h]
        rw [hμ_split, PMF.bind_bind]
        refine congrArg (PMF.bind (uniformOfFintype Bool)) (funext fun u ↦ ?_)
        rw [PMF.bind_map]
        have hsupp : ∀ xy ∈ (pi fun j : Fin k ↦
            if j = i then PMF.pure (if d i then (u, false) else (false, u))
            else coordDisjCond (d j)).support,
            (if d i then (xy i).1 else (xy i).2) = u := fun xy hxy ↦ by
          rw [PMF.mem_support_iff, pi_apply] at hxy
          have hi : (PMF.pure (if d i then (u, false) else (false, u))) (xy i) ≠ 0 := by
            intro h0; apply hxy; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using h0)
          have heq : xy i = (if d i then (u, false) else (false, u)) := by
            by_contra hne; exact hi (by simp [PMF.pure_apply, hne])
          cases hdi : d i <;> simp [hdi] at heq ⊢ <;> simp [heq]
        have hcongr :
            ((pi fun j : Fin k ↦
              if j = i then PMF.pure (if d i then (u, false) else (false, u))
              else coordDisjCond (d j)).bind fun xy ↦
              (outView π (fun j ↦ (xy j).1) (fun j ↦ (xy j).2)).map fun t ↦
                (if d i then (xy i).1 else (xy i).2, t)) =
            ((pi fun j : Fin k ↦
              if j = i then PMF.pure (if d i then (u, false) else (false, u))
              else coordDisjCond (d j)).bind fun xy ↦
              (outView π (fun j ↦ (xy j).1) (fun j ↦ (xy j).2)).map fun t ↦ (u, t)) := by
          ext p
          rw [PMF.bind_apply, PMF.bind_apply]
          refine tsum_congr fun xy ↦ ?_
          by_cases h0 : (pi fun j : Fin k ↦
              if j = i then PMF.pure (if d i then (u, false) else (false, u))
              else coordDisjCond (d j)) xy = 0
          · simp [h0]
          · rw [hsupp xy ((PMF.mem_support_iff _ _).mpr h0)]
        dsimp only [Function.comp_def]
        rw [hcongr, ← PMF.map_bind]
        cases hdi : d i <;> cases u <;>
          simp [hdi, p₀, p₁, ← pi_override_bind_outView π i d]
      have hI_R : mutualInfo (νd.map fun ω ↦ (ω.2.2.1, (ω.1 i, ω.2.1 i))) = 0 := by
        have h1 : (νd.map fun ω ↦ (ω.2.2.1, (ω.1 i, ω.2.1 i))) =
            π.pubDist.bind fun r' ↦ (coordDisjCond (d i)).map fun z' ↦ (r', z') := by
          have hstep : (νd.map fun ω ↦ (ω.2.2.1, (ω.1 i, ω.2.1 i))) =
              (pi fun j : Fin k ↦ coordDisjCond (d j)).bind fun xy ↦
                π.pubDist.bind fun r' ↦ PMF.pure (r', xy i) := by
            have h1 := CommProtocol.map_fullLaw_of_inputs_pub π (μd d)
              (fun x y r' ↦ (r', (x i, y i)))
            dsimp only [νd, μd, disjSelectorLaw] at h1 ⊢
            rw [PMF.bind_map] at h1
            exact h1
          rw [hstep]
          ext ⟨r₀, z₀⟩
          rw [PMF.bind_apply, PMF.bind_apply]
          simp_rw [PMF.bind_apply, PMF.map_apply, PMF.pure_apply]
          rw [tsum_fintype, tsum_fintype]
          simp_rw [tsum_fintype, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r' _ ↦ ?_
          rw [← Finset.mul_sum]
          trans π.pubDist r' * ∑ xy : Fin k → Bool × Bool,
              if (r₀, z₀) = (r', xy i) then (pi fun j : Fin k ↦ coordDisjCond (d j)) xy else 0
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun xy _ ↦ ?_
            split_ifs <;> ring
          · congr 1
            by_cases hr : r₀ = r'
            · subst hr
              simp only [Prod.mk.injEq, true_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
              have hF : (∑ xy : Fin k → Bool × Bool,
                  ∏ j : Fin k, if j = i then (if z₀ = xy j then coordDisjCond (d j) (xy j) else 0)
                    else coordDisjCond (d j) (xy j)) =
                  ∏ j : Fin k, ∑ z : Bool × Bool,
                    if j = i then (if z₀ = z then coordDisjCond (d j) z else 0)
                    else coordDisjCond (d j) z :=
                (Fintype.prod_sum fun j z ↦
                  if j = i then (if z₀ = z then coordDisjCond (d j) z else 0)
                  else coordDisjCond (d j) z).symm
              have hlhs : (∑ xy : Fin k → Bool × Bool,
                  if z₀ = xy i then (pi fun j : Fin k ↦ coordDisjCond (d j)) xy else 0) =
                  ∑ xy : Fin k → Bool × Bool, ∏ j : Fin k,
                    if j = i then (if z₀ = xy j then coordDisjCond (d j) (xy j) else 0)
                    else coordDisjCond (d j) (xy j) := by
                refine Finset.sum_congr rfl fun xy _ ↦ ?_
                rw [pi_apply]
                by_cases hzi : z₀ = xy i
                · rw [ite_eq_left hzi]
                  refine Finset.prod_congr rfl fun j _ ↦ ?_
                  by_cases hji : j = i
                  · subst hji; simp [hzi]
                  · simp [hji]
                · rw [ite_eq_right hzi]
                  exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hzi])).symm
              rw [hlhs, hF, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
              simp only [↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
              have hone : ∏ j ∈ Finset.univ.erase i,
                  (∑ z : Bool × Bool,
                    if j = i then (if z₀ = z then coordDisjCond (d j) z else 0)
                    else coordDisjCond (d j) z) = 1 :=
                Finset.prod_eq_one fun j hj ↦ by
                  simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte]
                  exact (tsum_fintype _).symm.trans (PMF.tsum_coe _)
              rw [hone, mul_one]
            · simp only [Prod.mk.injEq, hr, false_and, ↓reduceIte, Finset.sum_const_zero]
        rw [h1]
        exact mutualInfo_bind_map_prodMk π.pubDist (coordDisjCond (d i))
      -- Relate `I(U; (M, R, A))` to `I((X_i, Y_i); (M, A) | R)` using `I(R; (X_i, Y_i)) = 0`
      -- and the injection `u ↦ if d i then (u, false) else (false, u)` on `supp νd`.
      change mutualInfo J = _
      rw [hJ_law, mutualInfo_map, condMutualInfo_map]
      rw [mutualInfo_map] at hI_R
      have hsupp_xy : ∀ ω ∈ νd.support,
          (ω.1 i, ω.2.1 i) = if d i then (ω.1 i, false) else (false, ω.2.1 i) := fun ω hω ↦ by
        have hμ : (ω.1, ω.2.1) ∈ (μd d).support := by
          rw [PMF.mem_support_iff]; intro hz
          rw [PMF.mem_support_iff] at hω; apply hω; rw [π.fullLaw_apply, hz]; simp
        rw [PMF.mem_support_iff] at hμ
        dsimp only [μd, disjSelectorLaw] at hμ
        change ((pi fun j : Fin k ↦ coordDisjCond (d j)).map (prodVecEquiv k))
          (ω.1, ω.2.1) ≠ 0 at hμ
        rw [map_equiv_apply, pi_apply] at hμ
        have hi : coordDisjCond (d i) (ω.1 i, ω.2.1 i) ≠ 0 := by
          intro h0; apply hμ; exact Finset.prod_eq_zero (Finset.mem_univ i) h0
        cases hdi : d i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hx : ω.1 i = false
          · exact Prod.ext hx rfl
          · exfalso; apply hi
            rw [coordDisjCond, hdi, PMF.map_apply]
            exact tsum_eq_zero_iff.mpr fun u ↦ by
              rw [ite_eq_right]; intro h; exact hx (congrArg Prod.fst h)
        · simp only [↓reduceIte]
          by_cases hy : ω.2.1 i = false
          · exact Prod.ext rfl hy
          · exfalso; apply hi
            rw [coordDisjCond, hdi, PMF.map_apply]
            exact tsum_eq_zero_iff.mpr fun u ↦ by
              rw [ite_eq_right]; intro h; exact hy (congrArg Prod.snd h)
      let injU : Bool → Bool × Bool := fun u ↦ if d i then (u, false) else (false, u)
      have hinjU : Function.Injective injU := fun u₁ u₂ h ↦ by
        cases hdi : d i
        · simp only [injU, hdi, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and] at h
          exact h
        · simp only [injU, hdi, ↓reduceIte, Prod.mk.injEq, and_true] at h
          exact h
      have e1 : entropy (νd.map fun ω ↦ if d i then ω.1 i else ω.2.1 i) =
          entropy (νd.map fun ω ↦ (ω.1 i, ω.2.1 i)) :=
        (entropy_map_eq_of_comp νd
          (F := fun ω ↦ if d i then ω.1 i else ω.2.1 i) (G := fun ω ↦ (ω.1 i, ω.2.1 i))
          (e := injU) hinjU fun ω hω ↦ by
            have h := hsupp_xy ω hω
            cases hdi : d i
            · simp only [injU, hdi, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
            · simp only [injU, hdi, ↓reduceIte] at h ⊢; exact h).symm
      have e2 : entropy (νd.map fun ω ↦ (π.transcriptOf ω, ω.2.2.1, π.outOf ω)) =
          entropy (νd.map fun ω ↦ (ω.2.2.1, (π.transcriptOf ω, π.outOf ω))) :=
        entropy_map_eq_of_comp νd
          (F := fun ω ↦ (ω.2.2.1, (π.transcriptOf ω, π.outOf ω)))
          (G := fun ω ↦ (π.transcriptOf ω, ω.2.2.1, π.outOf ω))
          (e := fun t : π.Pub × π.Transcript × Bool ↦ (t.2.1, t.1, t.2.2))
          (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
      have e3 : entropy (νd.map fun ω ↦
            (if d i then ω.1 i else ω.2.1 i, (π.transcriptOf ω, ω.2.2.1, π.outOf ω))) =
          entropy (νd.map fun ω ↦
            (ω.2.2.1, (ω.1 i, ω.2.1 i), (π.transcriptOf ω, π.outOf ω))) :=
        (entropy_map_eq_of_comp νd
          (F := fun ω ↦ (if d i then ω.1 i else ω.2.1 i, (π.transcriptOf ω, ω.2.2.1, π.outOf ω)))
          (G := fun ω ↦ (ω.2.2.1, (ω.1 i, ω.2.1 i), (π.transcriptOf ω, π.outOf ω)))
          (e := fun t : Bool × (π.Transcript × π.Pub × Bool) ↦
            (t.2.2.1, injU t.1, (t.2.1, t.2.2.2)))
          (fun t₁ t₂ h ↦ by
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨hr, hu, hm, ha⟩
            exact Prod.ext (hinjU hu) (Prod.ext hm (Prod.ext hr ha)))
          fun ω hω ↦ by
            have h := hsupp_xy ω hω
            refine Prod.ext rfl (Prod.ext ?_ rfl)
            cases hdi : d i
            · simp only [injU, hdi, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
            · simp only [injU, hdi, ↓reduceIte] at h ⊢; exact h).symm
      linarith
    rw [← hMI_eq]
    cases hdi : d i <;> simp only [hdi, ↓reduceIte, Bool.false_eq_true, p₀, p₁] at hhell ⊢ <;>
      exact hhell
  have hsum_hell := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin k) _ ↦ hcoord_mi i
  rw [← Finset.mul_sum] at hsum_hell
  have hIC_le : π'.externalInfoCost (μd d) ≤ π.infoCost (disjSelectorLaw d) + 2 := by
    dsimp only [μd] at hIC' hExt
    linarith
  linarith

end DisjointnessLB

end

end Papers.arxiv_2607_07396
