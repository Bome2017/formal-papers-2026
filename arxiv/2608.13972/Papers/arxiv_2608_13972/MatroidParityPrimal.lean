module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroshi Hirai, "Horospherically convex
   optimization for fractional subspace packing and its applications", arXiv:2608.13972,
   https://arxiv.org/abs/2608.13972. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13972.MatroidParityAlgo
public import Papers.arxiv_2608_13972.ExactFPT
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional Linear Matroid Parity: Primal and Dual Half-Integrality (§4.1)

Formalizes the unconditional half-integrality of the fractional linear matroid parity LP `(3.1)`
and its dual `(3.2)` when `dim S_k = 2` (`main.tex:999-1002`), proving that `2 * τ*_{c, 1} ∈ ℕ`
for every integer weight `c : Fin m → ℕ`, that every extreme point `v` of the primal polytope `P_1`
lies in `{0, 1/2, 1}^m`, and that every nonempty face of `P_1` attains its coordinate minima at a
half-integral point, from Hiroshi Hirai, *Horospherically convex optimization for fractional
subspace packing and its applications* (`arXiv:2608.13972`).

## Main definitions

* `Papers.arxiv_2608_13972.IsExtremePoint`: extreme point of a subset of `ℝ^m`.
* `Papers.arxiv_2608_13972.IsFace`: face of a subset of `ℝ^m`.

## Main results

* `Papers.arxiv_2608_13972.two_mul_tauStar_eq_nat_of_dim_two`: for `∀ k, dim S_k = 2` and any
  integer weight `c : Fin m → ℕ`, `2 * τ*_{c, 1} ∈ ℕ`.
* `Papers.arxiv_2608_13972.extreme_point_half_integral`: every extreme point `v` of the primal
  feasible polytope `P_1` satisfies `v k ∈ {0, 1/2, 1}` for all `k`.
* `Papers.arxiv_2608_13972.exists_halfIntegral_coord_min_on_face`: coordinate minima over faces
  of the optimal face of `P_1` are attained at points in `{0, 1/2, 1}`.
-/

public section

namespace Papers.arxiv_2608_13972

open Submodule Finset Matrix EuclideanBuilding Filter Topology

/-! ### Half-integrality of `τ*_{c, 1}` for arbitrary `c : Fin m → ℕ` when `dim S_k = 2` -/

section DualHalfIntegrality

variable {K : Type*} [Field K] {n m : ℕ}

private noncomputable def fractPert (x : ℝ) : ℝ :=
  if 0 < Int.fract x ∧ Int.fract x < 1 / 2 then 1
  else if 1 / 2 < Int.fract x then -1
  else 0

private lemma fractPert_zero : fractPert 0 = 0 := by
  simp [fractPert, Int.fract_zero]

private lemma fractPert_pair_add_eq_zero {x y : ℝ} {c : ℕ} (hxy : x + y = (c : ℝ)) :
    fractPert x + fractPert y = 0 := by
  set fx := Int.fract x
  set fy := Int.fract y
  have hfx0 : 0 ≤ fx := Int.fract_nonneg x
  have hfx1 : fx < 1 := Int.fract_lt_one x
  have hfy0 : 0 ≤ fy := Int.fract_nonneg y
  have hfy1 : fy < 1 := Int.fract_lt_one y
  set z : ℤ := (c : ℤ) - ⌊x⌋ - ⌊y⌋
  have hz_eq : fx + fy = (z : ℝ) := by
    dsimp only [fx, fy, z, Int.fract]
    push_cast
    linarith
  have hz0 : (0 : ℤ) ≤ z := by
    have : ((0 : ℤ) : ℝ) ≤ (z : ℝ) := by rw [Int.cast_zero]; linarith
    exact_mod_cast this
  have hz2 : z < 2 := by
    have : (z : ℝ) < ((2 : ℤ) : ℝ) := by rw [Int.cast_ofNat]; linarith
    exact_mod_cast this
  have hcases : z = 0 ∨ z = 1 := by omega
  rcases hcases with hz | hz
  · rw [hz, Int.cast_zero] at hz_eq
    have hfx_eq : fx = 0 := by linarith
    have hfy_eq : fy = 0 := by linarith
    dsimp only [fractPert]
    change (if 0 < fx ∧ fx < 1 / 2 then (1 : ℝ) else if 1 / 2 < fx then -1 else 0) +
      (if 0 < fy ∧ fy < 1 / 2 then (1 : ℝ) else if 1 / 2 < fy then -1 else 0) = 0
    rw [hfx_eq, hfy_eq]; norm_num
  · rw [hz, Int.cast_one] at hz_eq
    dsimp only [fractPert]
    change (if 0 < fx ∧ fx < 1 / 2 then (1 : ℝ) else if 1 / 2 < fx then -1 else 0) +
      (if 0 < fy ∧ fy < 1 / 2 then (1 : ℝ) else if 1 / 2 < fy then -1 else 0) = 0
    by_cases h1 : 0 < fx ∧ fx < 1 / 2
    · split_ifs <;> linarith
    · by_cases h2 : 1 / 2 < fx
      · split_ifs with hA hB <;> first | linarith | exact absurd ⟨by linarith, by linarith⟩ hA
      · have hfx_half : fx = 1 / 2 := by
          by_cases h0 : fx = 0
          · linarith
          · have hpos : 0 < fx := lt_of_le_of_ne hfx0 (Ne.symm h0)
            by_contra hne
            have hlt : fx < 1 / 2 := lt_of_le_of_ne (le_of_not_gt h2) hne
            exact h1 ⟨hpos, hlt⟩
        have hfy_half : fy = 1 / 2 := by linarith
        rw [hfx_half, hfy_half]; norm_num

private lemma two_mul_int_of_fractPert_eq_zero {x : ℝ} (h : fractPert x = 0) :
    ∃ z : ℤ, 2 * x = (z : ℝ) := by
  set fx := Int.fract x
  have hfx0 : 0 ≤ fx := Int.fract_nonneg x
  have hfx1 : fx < 1 := Int.fract_lt_one x
  dsimp only [fractPert] at h
  change (if 0 < fx ∧ fx < 1 / 2 then (1 : ℝ) else if 1 / 2 < fx then -1 else 0) = 0 at h
  have hnot1 : ¬ (0 < fx ∧ fx < 1 / 2) := by
    intro h1; split_ifs at h; linarith
  have hnot2 : ¬ (1 / 2 < fx) := by
    intro h2; split_ifs at h; linarith
  by_cases h0 : fx = 0
  · refine ⟨2 * ⌊x⌋, ?_⟩
    have hx : x = ⌊x⌋ := by
      have := Int.fract_add_floor x; dsimp only [fx] at h0; linarith
    push_cast; linarith
  · have hhalf : fx = 1 / 2 := by
      have hpos : 0 < fx := lt_of_le_of_ne hfx0 (Ne.symm h0)
      by_contra hne
      exact hnot1 ⟨hpos, lt_of_le_of_ne (le_of_not_gt hnot2) hne⟩
    refine ⟨2 * ⌊x⌋ + 1, ?_⟩
    have hx : x = 1 / 2 + ⌊x⌋ := by
      have := Int.fract_add_floor x; dsimp only [fx] at hhalf; linarith
    push_cast; linarith

/-- **Half-integrality of `τ*_{c, 1}` when `dim S_k = 2`**:
for any subspaces `S_1, …, S_m ⊆ K^n` of dimension `2` and any integer weights `c : Fin m → ℕ`,
`2 * τ*_{c, 1}` is a natural number. -/
theorem two_mul_tauStar_eq_nat_of_dim_two {S : Fin m → Submodule K (Fin n → K)}
    (hdim2 : ∀ k, Module.finrank K (S k) = 2) (c : Fin m → ℕ) :
    ∃ t : ℕ, 2 * tauStar S (fun k => (c k : ℝ)) (fun _ => 1) = (t : ℝ) := by
  classical
  set cR : Fin m → ℝ := fun k => (c k : ℝ)
  set uR : Fin m → ℝ := fun _ => (1 : ℝ)
  have huR : ∀ k, 0 ≤ uR k := fun _ => zero_le_one
  obtain ⟨lam, yOpt, hdOpt, hvalOpt, hchain, hbot⟩ := exists_flag_support_opt_dual S cR uR huR
  obtain ⟨F, hF⟩ := CompleteFlag.exists_of_chain lam.support hchain
  let wOpt : Fin n → ℝ := fun i => lam (F.subspace i.succ)
  have hw0 : ∀ i, 0 ≤ wOpt i := fun i => hdOpt.1 _
  let pOpt : Fin n → ℝ := fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin n => i ≤ j), wOpt j
  have hpOpt_anti : Antitone pOpt := fun i₁ i₂ hle =>
    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact le_trans hle hj)
      (fun j _ _ => hw0 j)
  have hpOpt_nn : ∀ i, 0 ≤ pOpt i := fun i => Finset.sum_nonneg fun j _ => hw0 j
  have hdelta : ∀ i : Fin n, vecDelta pOpt i = wOpt i := fun i => by
    by_cases h : i.val + 1 < n
    · have hsplit : Finset.univ.filter (fun j : Fin n => i ≤ j) =
          insert i (Finset.univ.filter (fun j : Fin n => (⟨i.val + 1, h⟩ : Fin n) ≤ j)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, Fin.ext_iff]; omega
      have hni : i ∉ Finset.univ.filter (fun j : Fin n => (⟨i.val + 1, h⟩ : Fin n) ≤ j) := by
        simp [Fin.le_def]
      have h1 := sum_vecDelta_ge pOpt i
      have h2 := sum_vecDelta_ge pOpt ⟨i.val + 1, h⟩
      rw [hsplit, Finset.sum_insert hni, h2] at h1
      have hp1 : pOpt i = wOpt i + pOpt ⟨i.val + 1, h⟩ := by
        dsimp only [pOpt]; rw [hsplit, Finset.sum_insert hni]
      linarith
    · have hsing : Finset.univ.filter (fun j : Fin n => i ≤ j) = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_def, Fin.ext_iff]; omega
      have h1 := sum_vecDelta_ge pOpt i
      rw [hsing, Finset.sum_singleton] at h1
      dsimp only [pOpt] at h1
      rw [hsing, Finset.sum_singleton] at h1
      exact h1
  let rOpt : BuildingRep K n := ⟨pOpt, hpOpt_anti, F⟩
  have hlam_eq : lam = dualFinsuppOfRep rOpt := by
    ext X
    have hLHS : ∀ Z, ∑ W ∈ (dualFinsuppOfRep rOpt).support,
        dualFinsuppOfRep rOpt W * (if W = Z then (1 : ℝ) else 0) = dualFinsuppOfRep rOpt Z := by
      intro Z
      by_cases hm : Z ∈ (dualFinsuppOfRep rOpt).support
      · rw [Finset.sum_eq_single Z]
        · simp
        · intro W _ hW; simp [hW]
        · intro hn; exact (hn hm).elim
      · rw [Finsupp.notMem_support_iff.mp hm]
        refine Finset.sum_eq_zero fun W hW => ?_
        have hne : W ≠ Z := fun heq => hm (heq ▸ hW)
        simp [hne]
    by_cases hX : X ∈ lam.support
    · obtain ⟨j, hj⟩ := hF X hX
      cases j using Fin.cases with
      | zero => rw [F.subspace_zero] at hj; exact (hbot (hj ▸ hX)).elim
      | succ i =>
        have hsum := dualFinsuppOfRep_sum rOpt (fun Z => if Z = X then (1 : ℝ) else 0)
        rw [hLHS X] at hsum
        have hRHS : ∑ l : Fin n, vecDelta rOpt.vec l *
            (if rOpt.flag.subspace l.succ = X then (1 : ℝ) else 0) = vecDelta rOpt.vec i := by
          rw [Finset.sum_eq_single i]
          · simp [rOpt, hj]
          · intro l _ hli
            have hne : F.subspace l.succ ≠ X := fun heq => by
              have h1 := F.finrank_eq l.succ
              have h2 := F.finrank_eq i.succ
              rw [heq, ← hj] at h1
              have hv : l.val + 1 = i.val + 1 := by simpa [Fin.val_succ] using h1.symm.trans h2
              exact hli (Fin.ext (by omega))
            simp [rOpt, hne]
          · intro hn; exact (hn (Finset.mem_univ i)).elim
        rw [hRHS] at hsum; rw [hsum]; dsimp only [rOpt]; rw [hdelta i, ← hj]
    · have hlam0 : lam X = 0 := Finsupp.notMem_support_iff.mp hX
      have hsum := dualFinsuppOfRep_sum rOpt (fun Z => if Z = X then (1 : ℝ) else 0)
      rw [hLHS X] at hsum
      have hRHS : ∑ l : Fin n, vecDelta rOpt.vec l *
          (if rOpt.flag.subspace l.succ = X then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hle : F.subspace l.succ = X
        · have : wOpt l = 0 := by dsimp only [wOpt]; rw [hle]; exact hlam0
          simp [rOpt, hdelta l, this]
        · simp [rOpt, hle]
      rw [hRHS] at hsum; rw [hlam0, hsum]
  let dCoeff : Fin m → Fin n → ℕ := fun k i =>
    Module.finrank K (S k ⊓ F.subspace i.succ : Submodule K (Fin n → K)) -
      Module.finrank K (S k ⊓ F.subspace i.castSucc : Submodule K (Fin n → K))
  have hdCoeff_01 : ∀ k i, dCoeff k i = 0 ∨ dCoeff k i = 1 := fun k i => by
    have hle1 : Module.finrank K (S k ⊓ F.subspace i.castSucc : Submodule K (Fin n → K)) ≤
        Module.finrank K (S k ⊓ F.subspace i.succ : Submodule K (Fin n → K)) :=
      Submodule.finrank_mono (inf_le_inf_left (S k) (F.mono (Fin.castSucc_le_succ i)))
    have hsup1 := Submodule.finrank_sup_add_finrank_inf_eq (S k) (F.subspace i.succ)
    have hsup2 := Submodule.finrank_sup_add_finrank_inf_eq (S k) (F.subspace i.castSucc)
    have hsup_le : Module.finrank K (S k ⊔ F.subspace i.castSucc : Submodule K (Fin n → K)) ≤
        Module.finrank K (S k ⊔ F.subspace i.succ : Submodule K (Fin n → K)) :=
      Submodule.finrank_mono (sup_le_sup_left (F.mono (Fin.castSucc_le_succ i)) (S k))
    have hf1 := F.finrank_eq i.succ
    have hf2 := F.finrank_eq i.castSucc
    simp only [Fin.val_succ, Fin.val_castSucc] at hf1 hf2
    dsimp only [dCoeff]; omega
  have hdCoeff_cast : ∀ k i, (dCoeff k i : ℝ) =
      (Module.finrank K (S k ⊓ F.subspace i.succ : Submodule K (Fin n → K)) : ℝ) -
        (Module.finrank K (S k ⊓ F.subspace i.castSucc : Submodule K (Fin n → K)) : ℝ) :=
          fun k i => by
    have hle : Module.finrank K (S k ⊓ F.subspace i.castSucc : Submodule K (Fin n → K)) ≤
        Module.finrank K (S k ⊓ F.subspace i.succ : Submodule K (Fin n → K)) :=
      Submodule.finrank_mono (inf_le_inf_left (S k) (F.mono (Fin.castSucc_le_succ i)))
    dsimp only [dCoeff]; rw [Nat.cast_sub hle]
  have hdCoeff_sum : ∀ k : Fin m, ∑ i : Fin n, dCoeff k i = 2 := fun k => by
    have hR : (∑ i : Fin n, dCoeff k i : ℝ) = 2 := by
      have h1 : (∑ i : Fin n, (dCoeff k i : ℝ)) =
          ∑ i : Fin n, ((Module.finrank K (S k ⊓ F.subspace i.succ : Submodule K (Fin n → K)) : ℝ) -
            (Module.finrank K (S k ⊓ F.subspace i.castSucc : Submodule K (Fin n → K)) : ℝ)) :=
        Finset.sum_congr rfl fun i _ => hdCoeff_cast k i
      have h2 := sum_halfPairInd_mul_diff F (S k) (Fin.last n) (Fin.last n)
      have hhalf1 : ∀ j : Fin n, halfPairInd (Fin.last n) (Fin.last n) j = 1 := fun j => by
        rw [halfPairInd_eq_avg]; simp [Fin.val_last, j.isLt]
      simp_rw [hhalf1, one_mul] at h2
      rw [F.subspace_last, inf_top_eq, hdim2 k] at h2
      rw [h1, h2]; norm_num
    exact_mod_cast hR
  have hdCoeff_pair : ∀ k : Fin m,
      ∃ a b : Fin n, a ≠ b ∧ ∀ i : Fin n, dCoeff k i = if i = a ∨ i = b then 1 else 0 := by
    intro k
    set T := Finset.univ.filter fun i : Fin n => dCoeff k i = 1
    have hcard : T.card = 2 := by
      have hsum_eq : ∑ i : Fin n, dCoeff k i = T.card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases hdCoeff_01 k i with h | h <;> simp [h]
      linarith [hdCoeff_sum k]
    obtain ⟨a, b, hab, hT_eq⟩ := Finset.card_eq_two.mp hcard
    refine ⟨a, b, hab, fun i => ?_⟩
    by_cases hi : i = a ∨ i = b
    · have hmem : i ∈ T := by rw [hT_eq]; simp [hi]
      simpa [hi] using (Finset.mem_filter.mp hmem).2
    · have hnm : i ∉ T := by rw [hT_eq]; simp [hi]
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hnm
      rcases hdCoeff_01 k i with h0 | h1
      · simp [hi, h0]
      · exact (hnm h1).elim
  -- Fixed-flag LP identical to Lemma 3.6.
  let Row := Fin n ⊕ Fin n ⊕ Fin m ⊕ Fin m
  let AR : Matrix Row (Fin n ⊕ Fin m) ℝ := Matrix.of fun row col =>
    match row, col with
    | Sum.inl i, Sum.inl j => if j = i then -1 else 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr (Sum.inl i), Sum.inl j =>
        if h : i.val + 1 < n then
          (if j = ⟨i.val + 1, h⟩ then (1 : ℝ) else 0) - (if j = i then 1 else 0)
        else 0
    | Sum.inr (Sum.inl _), Sum.inr _ => 0
    | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl _ => 0
    | Sum.inr (Sum.inr (Sum.inl k)), Sum.inr l => if l = k then -1 else 0
    | Sum.inr (Sum.inr (Sum.inr k)), Sum.inl i => -(dCoeff k i : ℝ)
    | Sum.inr (Sum.inr (Sum.inr k)), Sum.inr l => if l = k then -1 else 0
  let bR : Row → ℝ := fun row =>
    match row with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (Sum.inl _)) => 0
    | Sum.inr (Sum.inr (Sum.inr k)) => -(c k : ℝ)
  let objR : Fin n ⊕ Fin m → ℝ := fun _ => 1
  let z0 : Fin n ⊕ Fin m → ℝ := Sum.elim pOpt yOpt
  have hmul_inl : ∀ (z : Fin n ⊕ Fin m → ℝ) (i : Fin n),
      (AR *ᵥ z) (Sum.inl i) = -z (Sum.inl i) := fun z i => by
    simp only [AR, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hn; exact (hn (Finset.mem_univ i)).elim
  have hmul_anti : ∀ (z : Fin n ⊕ Fin m → ℝ) (i : Fin n),
      (AR *ᵥ z) (Sum.inr (Sum.inl i)) =
        if h : i.val + 1 < n then z (Sum.inl ⟨i.val + 1, h⟩) - z (Sum.inl i) else 0 := fun z i => by
    simp only [AR, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type, zero_mul,
      Finset.sum_const_zero, add_zero]
    split_ifs with h
    · simp_rw [sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single ⟨i.val + 1, h⟩]
        · simp
        · intro j _ hj; simp [hj]
        · intro hn; exact (hn (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · intro hn; exact (hn (Finset.mem_univ _)).elim
    · simp
  have hmul_y : ∀ (z : Fin n ⊕ Fin m → ℝ) (k : Fin m),
      (AR *ᵥ z) (Sum.inr (Sum.inr (Sum.inl k))) = -z (Sum.inr k) := fun z k => by
    simp only [AR, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type, zero_mul,
      Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk; simp [hlk]
    · intro hn; exact (hn (Finset.mem_univ k)).elim
  have hmul_cov : ∀ (z : Fin n ⊕ Fin m → ℝ) (k : Fin m),
      (AR *ᵥ z) (Sum.inr (Sum.inr (Sum.inr k))) =
        -(∑ i : Fin n, (dCoeff k i : ℝ) * z (Sum.inl i)) - z (Sum.inr k) := fun z k => by
    simp only [AR, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type]
    have h2 : ∑ l : Fin m, (if l = k then (-1 : ℝ) else 0) * z (Sum.inr l) = -z (Sum.inr k) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [hlk]
      · intro hn; exact (hn (Finset.mem_univ k)).elim
    have h1 : ∑ i : Fin n, -(dCoeff k i : ℝ) * z (Sum.inl i) =
        -(∑ i : Fin n, (dCoeff k i : ℝ) * z (Sum.inl i)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2]; ring
  have hfeas_iff : ∀ z : Fin n ⊕ Fin m → ℝ, AR *ᵥ z ≤ bR ↔
      (∀ i, 0 ≤ z (Sum.inl i)) ∧ Antitone (fun i => z (Sum.inl i)) ∧
      (∀ k, 0 ≤ z (Sum.inr k)) ∧
      (∀ k, (c k : ℝ) ≤ (∑ i : Fin n, (dCoeff k i : ℝ) * z (Sum.inl i)) + z (Sum.inr k)) := by
    intro z
    constructor
    · intro hle
      refine ⟨fun i => by
          have hi := hle (Sum.inl i); rw [hmul_inl] at hi; dsimp [bR] at hi; linarith,
        ?_,
        fun k => by
          have hk := hle (Sum.inr (Sum.inr (Sum.inl k)))
          rw [hmul_y] at hk; dsimp [bR] at hk; linarith,
        fun k => by
          have hk := hle (Sum.inr (Sum.inr (Sum.inr k)))
          rw [hmul_cov] at hk; dsimp [bR] at hk; linarith⟩
      intro a b hab
      suffices ∀ (k : ℕ) (a b : Fin n), a.val ≤ b.val → b.val - a.val = k →
          z (Sum.inl b) ≤ z (Sum.inl a) from this (b.val - a.val) a b hab rfl
      intro k
      induction k with
      | zero => intro a b hab hd; rw [show a = b from Fin.ext (by omega)]
      | succ t ih =>
        intro a b hab hd
        have ha1 : a.val + 1 < n := by omega
        have hstep := hle (Sum.inr (Sum.inl a))
        rw [hmul_anti, dite_eq_left ha1] at hstep
        dsimp [bR] at hstep
        exact (ih ⟨a.val + 1, ha1⟩ b (by dsimp; omega) (by dsimp; omega)).trans (by linarith)
    · rintro ⟨hp0, hanti, hy0, hcov⟩ row
      rcases row with i | i | k | k
      · rw [hmul_inl]; dsimp [bR]; linarith [hp0 i]
      · rw [hmul_anti]; dsimp [bR]
        split_ifs with h
        · linarith [hanti (Fin.le_def.mpr (Nat.le_succ i.val) : i ≤ ⟨i.val + 1, h⟩)]
        · exact le_rfl
      · rw [hmul_y]; dsimp [bR]; linarith [hy0 k]
      · rw [hmul_cov]; dsimp [bR]; linarith [hcov k]
  have hz0_feas : AR *ᵥ z0 ≤ bR := (hfeas_iff z0).mpr ⟨hpOpt_nn, hpOpt_anti, hdOpt.2.1, fun k => by
    have hk := hdOpt.2.2 k
    rw [hlam_eq, dualFinsuppOfRep_subspace, subspacePairing_mk,
      repSubspacePairing_eq_sum_diff] at hk
    have hsum : ∑ i : Fin n, (dCoeff k i : ℝ) * pOpt i =
        ∑ i : Fin n, pOpt i *
          ((Module.finrank K (S k ⊓ F.subspace i.succ : Submodule K (Fin n → K)) : ℝ) -
            (Module.finrank K (S k ⊓ F.subspace i.castSucc : Submodule K (Fin n → K)) : ℝ)) :=
      Finset.sum_congr rfl fun i _ => by rw [hdCoeff_cast k i, mul_comm]
    simp only [z0, rOpt, cR, Sum.elim_inl, Sum.elim_inr] at hk ⊢
    linarith⟩
  have hz0_val : objR ⬝ᵥ z0 = tauStar S cR uR := by
    have h1 : objR ⬝ᵥ z0 = (∑ i : Fin n, pOpt i) + ∑ k : Fin m, yOpt k := by
      simp [objR, z0, dotProduct, Fintype.sum_sum_type]
    rw [h1, ← dualFinsuppOfRep_hittingObj rOpt, hittingObj_eq_sum]
    rw [dualObj_eq_add] at hvalOpt
    simpa [hlam_eq, uR] using hvalOpt
  have hz0_opt : ∀ z, AR *ᵥ z ≤ bR → objR ⬝ᵥ z0 ≤ objR ⬝ᵥ z := fun z hz => by
    obtain ⟨hp0, hanti, hy0, hcov⟩ := (hfeas_iff z).mp hz
    let rz : BuildingRep K n := ⟨fun i => z (Sum.inl i), hanti, F⟩
    have hd_z : IsDualFeasible S cR (dualFinsuppOfRep rz) (fun k => z (Sum.inr k)) := by
      refine ⟨dualFinsuppOfRep_nonneg hp0, hy0, fun k => ?_⟩
      rw [dualFinsuppOfRep_subspace, subspacePairing_mk, repSubspacePairing_eq_sum_diff]
      have hsum : ∑ i : Fin n, z (Sum.inl i) *
          ((Module.finrank K (S k ⊓ F.subspace i.succ : Submodule K (Fin n → K)) : ℝ) -
            (Module.finrank K (S k ⊓ F.subspace i.castSucc : Submodule K (Fin n → K)) : ℝ)) =
          ∑ i : Fin n, (dCoeff k i : ℝ) * z (Sum.inl i) :=
        Finset.sum_congr rfl fun i _ => by rw [← hdCoeff_cast k i, mul_comm]
      dsimp only [rz, cR] at hcov ⊢
      linarith [hcov k]
    have hobj_z : dualObj uR (dualFinsuppOfRep rz) (fun k => z (Sum.inr k)) = objR ⬝ᵥ z := by
      change hittingObj (dualFinsuppOfRep rz) + ∑ k : Fin m, uR k * z (Sum.inr k) = objR ⬝ᵥ z
      rw [dualFinsuppOfRep_hittingObj rz]
      simp [objR, rz, uR, dotProduct, Fintype.sum_sum_type]
    rw [hz0_val, ← hobj_z]
    exact tauStar_le_dualObj huR hd_z
  have hneg : ∀ j : Fin n ⊕ Fin m,
      ∃ idx : Row, (∀ l, AR idx l = if l = j then -1 else 0) ∧ bR idx = 0 := fun j => by
    rcases j with i | k
    · refine ⟨Sum.inl i, fun l => ?_, rfl⟩
      rcases l with j' | l' <;> simp [AR]
    · refine ⟨Sum.inr (Sum.inr (Sum.inl k)), fun l => ?_, rfl⟩
      rcases l with j' | l' <;> simp [AR]
  obtain ⟨zStar, rows, hzStar_feas, hzStar_val, hzStar_tight, hdet_ne⟩ :=
    exists_opt_vertex AR bR objR hneg hz0_feas hz0_opt
  -- Define perturbation `v` annihilated by every tight row at `zStar`.
  let vp : Fin n → ℝ := fun i => fractPert (zStar (Sum.inl i))
  let vy : Fin m → ℝ := fun k =>
    if zStar (Sum.inr k) = 0 then 0 else -(∑ i : Fin n, (dCoeff k i : ℝ) * vp i)
  let v : Fin n ⊕ Fin m → ℝ := Sum.elim vp vy
  have hv_tight : ∀ row : Row, (AR *ᵥ zStar) row = bR row → (AR *ᵥ v) row = 0 := by
    intro row ht
    rcases row with i | i | k | k
    · rw [hmul_inl] at ht ⊢; dsimp only [bR] at ht
      have h0 : zStar (Sum.inl i) = 0 := by linarith
      simp [v, vp, h0, fractPert_zero]
    · rw [hmul_anti] at ht ⊢; dsimp only [bR] at ht
      split_ifs at ht ⊢ with h
      · have heq : zStar (Sum.inl ⟨i.val + 1, h⟩) = zStar (Sum.inl i) := by linarith
        simp [v, vp, heq]
      · rfl
    · rw [hmul_y] at ht ⊢; dsimp only [bR] at ht
      have h0 : zStar (Sum.inr k) = 0 := by linarith
      simp [v, vy, h0]
    · rw [hmul_cov] at ht ⊢; dsimp only [bR] at ht
      by_cases hy0 : zStar (Sum.inr k) = 0
      · obtain ⟨a, b, hab, hpair⟩ := hdCoeff_pair k
        have hsum_z : ∑ i : Fin n, (dCoeff k i : ℝ) * zStar (Sum.inl i) =
            zStar (Sum.inl a) + zStar (Sum.inl b) := by
          have h1 : ∀ i : Fin n, (dCoeff k i : ℝ) * zStar (Sum.inl i) =
              (if i = a then zStar (Sum.inl a) else 0) +
              (if i = b then zStar (Sum.inl b) else 0) := fun i => by
            rw [hpair i]
            by_cases hia : i = a
            · subst hia; simp [hab]
            · by_cases hib : i = b
              · subst hib; simp [hia]
              · simp [hia, hib]
          simp_rw [h1, Finset.sum_add_distrib]
          simp
        have hsum_v : ∑ i : Fin n, (dCoeff k i : ℝ) * vp i = vp a + vp b := by
          have h1 : ∀ i : Fin n, (dCoeff k i : ℝ) * vp i =
              (if i = a then vp a else 0) + (if i = b then vp b else 0) := fun i => by
            rw [hpair i]
            by_cases hia : i = a
            · subst hia; simp [hab]
            · by_cases hib : i = b
              · subst hib; simp [hia]
              · simp [hia, hib]
          simp_rw [h1, Finset.sum_add_distrib]
          simp
        have hab_c : zStar (Sum.inl a) + zStar (Sum.inl b) = (c k : ℝ) := by linarith
        have hvab : vp a + vp b = 0 := fractPert_pair_add_eq_zero hab_c
        simp only [v, Sum.elim_inl, Sum.elim_inr, vy, hy0, ↓reduceIte, sub_zero, hsum_v, hvab,
          neg_zero]
      · simp only [v, Sum.elim_inl, Sum.elim_inr, vy, hy0, ↓reduceIte]
        ring
  have hv_mul : (AR.submatrix rows id) *ᵥ v = 0 := by
    funext j
    have h1 := hv_tight (rows j) (hzStar_tight j)
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using h1
  have hv0 : v = 0 := by
    have hunit : IsUnit (AR.submatrix rows id).det := isUnit_iff_ne_zero.mpr hdet_ne
    have hinv := congrArg ((AR.submatrix rows id)⁻¹ *ᵥ ·) hv_mul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
    exact hinv
  have hp_half : ∀ i : Fin n, ∃ zi : ℤ, 2 * zStar (Sum.inl i) = (zi : ℝ) := fun i =>
    two_mul_int_of_fractPert_eq_zero (congrFun hv0 (Sum.inl i))
  have hy_half : ∀ k : Fin m, ∃ zk : ℤ, 2 * zStar (Sum.inr k) = (zk : ℝ) := fun k => by
    obtain ⟨hp0, hanti, hy0, hcov⟩ := (hfeas_iff zStar).mp hzStar_feas
    by_cases h0 : zStar (Sum.inr k) = 0
    · exact ⟨0, by simp [h0]⟩
    · have hpos : 0 < zStar (Sum.inr k) := lt_of_le_of_ne (hy0 k) (Ne.symm h0)
      have htight : (∑ i : Fin n, (dCoeff k i : ℝ) * zStar (Sum.inl i)) + zStar (Sum.inr k) =
          (c k : ℝ) := by
        by_contra hne
        have hgt : (c k : ℝ) < (∑ i : Fin n, (dCoeff k i : ℝ) * zStar (Sum.inl i)) +
            zStar (Sum.inr k) := lt_of_le_of_ne (hcov k) (Ne.symm hne)
        let y' : ℝ := max 0 ((c k : ℝ) - ∑ i : Fin n, (dCoeff k i : ℝ) * zStar (Sum.inl i))
        have hy'_lt : y' < zStar (Sum.inr k) := max_lt hpos (by linarith)
        let z' : Fin n ⊕ Fin m → ℝ := Function.update zStar (Sum.inr k) y'
        have hz'_feas : AR *ᵥ z' ≤ bR := (hfeas_iff z').mpr ⟨
          fun i => by simpa [z'] using hp0 i,
          fun a b hab => by simpa [z'] using hanti hab,
          fun l => by
            dsimp only [z']; by_cases hlk : l = k
            · subst hlk; simp [y']
            · simp [Function.update_of_ne, hlk, hy0 l],
          fun l => by
            dsimp only [z']
            have hsum_upd : ∑ i : Fin n,
                (dCoeff l i : ℝ) * Function.update zStar (Sum.inr k) y' (Sum.inl i) =
                ∑ i : Fin n, (dCoeff l i : ℝ) * zStar (Sum.inl i) :=
              Finset.sum_congr rfl fun i _ => by rw [Function.update_of_ne (by simp)]
            rw [hsum_upd]
            by_cases hlk : l = k
            · subst hlk; rw [Function.update_self]
              linarith [le_max_right (0 : ℝ) ((c l : ℝ) -
                ∑ i : Fin n, (dCoeff l i : ℝ) * zStar (Sum.inl i))]
            · have hne' : (Sum.inr l : Fin n ⊕ Fin m) ≠ Sum.inr k := fun h => hlk (Sum.inr.inj h)
              rw [Function.update_of_ne hne']
              exact hcov l⟩
        have hobj_lt : objR ⬝ᵥ z' < objR ⬝ᵥ zStar := by
          simp only [objR, dotProduct, one_mul, Fintype.sum_sum_type, z']
          have h1 : ∑ i : Fin n, Function.update zStar (Sum.inr k) y' (Sum.inl i) =
              ∑ i : Fin n, zStar (Sum.inl i) :=
            Finset.sum_congr rfl fun i _ => Function.update_of_ne (by simp) _ _
          rw [h1]
          have h2 : ∑ l : Fin m, Function.update zStar (Sum.inr k) y' (Sum.inr l) <
              ∑ l : Fin m, zStar (Sum.inr l) := by
            refine Finset.sum_lt_sum (fun l _ => ?_) ⟨k, Finset.mem_univ k, by simp [hy'_lt]⟩
            by_cases hlk : l = k
            · subst hlk; simp [hy'_lt.le]
            · have hne' : (Sum.inr l : Fin n ⊕ Fin m) ≠ Sum.inr k := fun h => hlk (Sum.inr.inj h)
              simp [Function.update_of_ne hne']
          linarith
        linarith [hz0_opt z' hz'_feas, hzStar_val]
      choose zi hzi using hp_half
      refine ⟨2 * (c k : ℤ) - ∑ i : Fin n, (dCoeff k i : ℤ) * zi i, ?_⟩
      push_cast
      have hsum_z : ∑ i : Fin n, (dCoeff k i : ℝ) * (zi i : ℝ) =
          2 * ∑ i : Fin n, (dCoeff k i : ℝ) * zStar (Sum.inl i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [← hzi i]; ring
      rw [hsum_z]
      linarith
  choose zi hzi using hp_half
  choose zk hzk using hy_half
  set totalZ : ℤ := (∑ i : Fin n, zi i) + ∑ k : Fin m, zk k
  have htot_eq : 2 * tauStar S cR uR = (totalZ : ℝ) := by
    rw [← hz0_val, ← hzStar_val]
    simp only [objR, dotProduct, one_mul, Fintype.sum_sum_type, mul_add, Finset.mul_sum, totalZ,
      Int.cast_add, Int.cast_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => hzi i
    · exact Finset.sum_congr rfl fun k _ => hzk k
  have hnn : (0 : ℝ) ≤ (totalZ : ℝ) := by
    rw [← htot_eq]; linarith [tauStar_nonneg huR (S := S) (c := cR)]
  have hnnZ : 0 ≤ totalZ := by exact_mod_cast hnn
  exact ⟨totalZ.toNat, by rw [htot_eq]; exact_mod_cast (Int.toNat_of_nonneg hnnZ).symm⟩

end DualHalfIntegrality

/-! ### Extreme points of the primal polytope `P_1` are half-integral -/

section PrimalHalfIntegrality

variable {K : Type*} [Field K] {n m : ℕ}

/-- Extreme point of a set `P ⊆ ℝ^m`. -/
@[expose]
def IsExtremePoint {m : ℕ} (P : Set (Fin m → ℝ)) (v : Fin m → ℝ) : Prop :=
  v ∈ P ∧ ∀ x ∈ P, ∀ y ∈ P, ∀ t : ℝ, 0 < t → t < 1 → (1 - t) • x + t • y = v → x = v ∧ y = v

/-- Face of a set `P ⊆ ℝ^m`. -/
@[expose]
def IsFace {m : ℕ} (P F : Set (Fin m → ℝ)) : Prop :=
  F ⊆ P ∧ ∀ x ∈ P, ∀ y ∈ P, ∀ t : ℝ, 0 < t → t < 1 → (1 - t) • x + t • y ∈ F → x ∈ F ∧ y ∈ F

private lemma isExtremePoint_of_isFace {P F : Set (Fin m → ℝ)} {v : Fin m → ℝ}
    (hface : IsFace P F) (hv : IsExtremePoint F v) : IsExtremePoint P v :=
  ⟨hface.1 hv.1, fun x hx y hy t ht0 ht1 hcomb =>
    let ⟨hxF, hyF⟩ := hface.2 x hx y hy t ht0 ht1 (hcomb.symm ▸ hv.1)
    hv.2 x hxF y hyF t ht0 ht1 hcomb⟩

private abbrev Sig (n m : ℕ) := (Fin m → Fin (n + 1)) × Fin (n + 1)

private noncomputable def matP1 (S : Fin m → Submodule K (Fin n → K)) :
    Matrix (Sig n m ⊕ Fin m ⊕ Fin m) (Fin m) ℝ := by
  classical
  exact Matrix.of fun row k =>
    match row with
    | Sum.inl s =>
        if _h : ∃ X : Submodule K (Fin n → K),
            (∀ l, Module.finrank K (S l ⊓ X : Submodule K (Fin n → K)) = (s.1 l).val) ∧
            Module.finrank K X = s.2.val then
          ((s.1 k).val : ℝ)
        else 0
    | Sum.inr (Sum.inl l) => if k = l then -1 else 0
    | Sum.inr (Sum.inr l) => if k = l then 1 else 0

private noncomputable def rhsP1 (S : Fin m → Submodule K (Fin n → K)) :
    Sig n m ⊕ Fin m ⊕ Fin m → ℝ := by
  classical
  exact fun row =>
    match row with
    | Sum.inl s =>
        if _h : ∃ X : Submodule K (Fin n → K),
            (∀ l, Module.finrank K (S l ⊓ X : Submodule K (Fin n → K)) = (s.1 l).val) ∧
            Module.finrank K X = s.2.val then
          (s.2.val : ℝ)
        else 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr _) => 1

private lemma continuous_dotProduct_right {m : ℕ} (a : Fin m → ℝ) :
    Continuous (fun y : Fin m → ℝ => a ⬝ᵥ y) := by
  have h : ∀ s : Finset (Fin m), Continuous (fun y : Fin m → ℝ => ∑ k ∈ s, a k * y k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (continuous_const.mul (continuous_apply j)).add ih
  exact h Finset.univ

private lemma matP1_mulVec_le_iff (S : Fin m → Submodule K (Fin n → K)) (x : Fin m → ℝ) :
    matP1 S *ᵥ x ≤ rhsP1 S ↔ IsPrimalFeasible S (fun _ => 1) x := by
  classical
  have hle_n : ∀ W : Submodule K (Fin n → K), Module.finrank K W ≤ n := fun W => by
    simpa [Module.finrank_pi] using Submodule.finrank_le W
  constructor
  · intro hle
    refine ⟨fun X => ?_, fun k => ⟨?_, ?_⟩⟩
    · let s : Sig n m :=
        (fun l => ⟨Module.finrank K (S l ⊓ X : Submodule K (Fin n → K)),
            Nat.lt_succ_of_le (hle_n _)⟩,
         ⟨Module.finrank K X, Nat.lt_succ_of_le (hle_n X)⟩)
      have hex : ∃ Y : Submodule K (Fin n → K),
          (∀ l, Module.finrank K (S l ⊓ Y : Submodule K (Fin n → K)) = (s.1 l).val) ∧
          Module.finrank K Y = s.2.val := ⟨X, fun _ => rfl, rfl⟩
      have hrow := hle (Sum.inl s)
      simp only [matP1, rhsP1, Matrix.mulVec, dotProduct, Matrix.of_apply, hex, ↓reduceDIte] at hrow
      simpa [s, mul_comm] using hrow
    · have hrow := hle (Sum.inr (Sum.inl k))
      simp only [matP1, rhsP1, Matrix.mulVec, dotProduct, Matrix.of_apply] at hrow
      rw [Finset.sum_eq_single k] at hrow
      · simp at hrow; linarith
      · intro l _ hlk; simp [hlk]
      · intro hn; exact (hn (Finset.mem_univ k)).elim
    · have hrow := hle (Sum.inr (Sum.inr k))
      simp only [matP1, rhsP1, Matrix.mulVec, dotProduct, Matrix.of_apply] at hrow
      rw [Finset.sum_eq_single k] at hrow
      · simp only [↓reduceIte, one_mul] at hrow; exact hrow
      · intro l _ hlk; simp [hlk]
      · intro hn; exact (hn (Finset.mem_univ k)).elim
  · rintro ⟨hX, hbox⟩ row
    rcases row with s | k | k
    · simp only [matP1, rhsP1, Matrix.mulVec, dotProduct, Matrix.of_apply]
      split_ifs with hex
      · obtain ⟨X, hXs, hXdim⟩ := hex
        have h := hX X
        rw [hXdim] at h
        refine (Finset.sum_congr rfl fun l _ => ?_).le.trans h
        rw [hXs l, mul_comm]
      · simp
    · simp only [matP1, rhsP1, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [Finset.sum_eq_single k]
      · simp; linarith [(hbox k).1]
      · intro l _ hlk; simp [hlk]
      · intro hn; exact (hn (Finset.mem_univ k)).elim
    · simp only [matP1, rhsP1, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, one_mul]; exact (hbox k).2
      · intro l _ hlk; simp [hlk]
      · intro hn; exact (hn (Finset.mem_univ k)).elim

private lemma isCompact_primalPolytope (S : Fin m → Submodule K (Fin n → K)) :
    IsCompact {x : Fin m → ℝ | IsPrimalFeasible S (fun _ => 1) x} := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin m => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : {x : Fin m → ℝ | IsPrimalFeasible S (fun _ => 1) x} ⊆
      Set.pi Set.univ fun _ : Fin m => Set.Icc (0 : ℝ) 1 := fun x hx k _ => hx.2 k
  have hclosed : IsClosed {x : Fin m → ℝ | IsPrimalFeasible S (fun _ => 1) x} := by
    have heq : {x : Fin m → ℝ | IsPrimalFeasible S (fun _ => 1) x} =
        ⋂ r : Sig n m ⊕ Fin m ⊕ Fin m, {x : Fin m → ℝ | (matP1 S *ᵥ x) r ≤ rhsP1 S r} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, ← matP1_mulVec_le_iff]
      rfl
    rw [heq]
    refine isClosed_iInter fun r => isClosed_le ?_ continuous_const
    exact continuous_dotProduct_right (matP1 S r)
  exact hbox.of_isClosed_subset hclosed hsub

/-- **Primal half-integrality**: when `dim S_k = 2` for all `k`, every extreme point `v` of the
primal feasible polytope `P_1 = {x | IsPrimalFeasible S 1 x}` lies in `{0, 1/2, 1}^m`. -/
theorem extreme_point_half_integral {S : Fin m → Submodule K (Fin n → K)}
    (hdim2 : ∀ k, Module.finrank K (S k) = 2) {v : Fin m → ℝ}
    (hv : IsExtremePoint {x : Fin m → ℝ | IsPrimalFeasible S (fun _ => 1) x} v) :
    ∀ k : Fin m, v k = 0 ∨ v k = 1 / 2 ∨ v k = 1 := by
  classical
  let P1 : Set (Fin m → ℝ) := {x | IsPrimalFeasible S (fun _ => 1) x}
  let A := matP1 S
  let b := rhsP1 S
  have hv_le : A *ᵥ v ≤ b := (matP1_mulVec_le_iff S v).mpr hv.1
  -- Step 1: Any direction `w` annihilated by all tight rows of `A` at `v` must be `0`.
  have htight_inj : ∀ w : Fin m → ℝ,
      (∀ r, (A *ᵥ v) r = b r → (A *ᵥ w) r = 0) → w = 0 := by
    intro w hw
    let Snt : Finset (Sig n m ⊕ Fin m ⊕ Fin m) :=
      Finset.univ.filter fun r => (A *ᵥ v) r ≠ b r
    have hδ : ∃ δ : ℝ, 0 < δ ∧ A *ᵥ (v + δ • w) ≤ b ∧ A *ᵥ (v - δ • w) ≤ b := by
      by_cases hne : Snt.Nonempty
      · let ratio (r : Sig n m ⊕ Fin m ⊕ Fin m) : ℝ :=
          if (A *ᵥ w) r = 0 then 1 else (b r - (A *ᵥ v) r) / |(A *ᵥ w) r|
        have hpos : ∀ r ∈ Snt, 0 < ratio r := fun r hr => by
          dsimp only [ratio]
          split_ifs with h0
          · exact zero_lt_one
          · have hlt : (A *ᵥ v) r < b r := lt_of_le_of_ne (hv_le r) (Finset.mem_filter.mp hr).2
            exact div_pos (sub_pos.mpr hlt) (abs_pos.mpr h0)
        obtain ⟨r0, hr0, hmin⟩ := Snt.exists_min_image ratio hne
        refine ⟨ratio r0, hpos r0 hr0, fun r => ?_, fun r => ?_⟩
        · rw [Matrix.mulVec_add, Matrix.mulVec_smul]
          by_cases ht : (A *ᵥ v) r = b r
          · simp [ht, hw r ht]
          · have hrS : r ∈ Snt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
            have hle := hmin r hrS
            dsimp only [ratio] at hle
            by_cases h0 : (A *ᵥ w) r = 0
            · simp [h0, hv_le r]
            · simp only [h0, ↓reduceIte] at hle
              have hprod : ratio r0 * |(A *ᵥ w) r| ≤ b r - (A *ᵥ v) r :=
                (le_div_iff₀ (abs_pos.mpr h0)).mp hle
              have habs : ratio r0 * (A *ᵥ w) r ≤ ratio r0 * |(A *ᵥ w) r| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt (hpos r0 hr0))
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
        · rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
          by_cases ht : (A *ᵥ v) r = b r
          · simp [ht, hw r ht]
          · have hrS : r ∈ Snt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
            have hle := hmin r hrS
            dsimp only [ratio] at hle
            by_cases h0 : (A *ᵥ w) r = 0
            · simp [h0, hv_le r]
            · simp only [h0, ↓reduceIte] at hle
              have hprod : ratio r0 * |(A *ᵥ w) r| ≤ b r - (A *ᵥ v) r :=
                (le_div_iff₀ (abs_pos.mpr h0)).mp hle
              have habs : -(ratio r0 * (A *ᵥ w) r) ≤ ratio r0 * |(A *ᵥ w) r| := by
                have := neg_le_abs ((A *ᵥ w) r)
                nlinarith [hpos r0 hr0]
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
      · refine ⟨1, zero_lt_one, fun r => ?_, fun r => ?_⟩
        · have ht : (A *ᵥ v) r = b r := by
            by_contra hne'; exact hne ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩⟩
          rw [Matrix.mulVec_add, Matrix.mulVec_smul]; simp [ht, hw r ht]
        · have ht : (A *ᵥ v) r = b r := by
            by_contra hne'; exact hne ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩⟩
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul]; simp [ht, hw r ht]
    obtain ⟨δ, hδ_pos, hplus, hminus⟩ := hδ
    have hp_mem : v + δ • w ∈ P1 := (matP1_mulVec_le_iff S _).mp hplus
    have hm_mem : v - δ • w ∈ P1 := (matP1_mulVec_le_iff S _).mp hminus
    have hcomb : (1 - (1 / 2 : ℝ)) • (v + δ • w) + (1 / 2 : ℝ) • (v - δ • w) = v := by
      ext k; simp; ring
    have heq := (hv.2 _ hp_mem _ hm_mem (1 / 2) (by norm_num) (by norm_num) hcomb).1
    have hdw : δ • w = 0 := by
      ext k; have hk := congrFun heq k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_eq_left, mul_eq_zero] at hk
      rcases hk with hδ0 | hwk
      · exact (ne_of_gt hδ_pos hδ0).elim
      · simp [hwk]
    exact (smul_eq_zero.mp hdw).resolve_left (ne_of_gt hδ_pos)
  -- Step 2: Construct nonnegative integer normal `c0 : Fin m → ℕ` supported on `{k | v k ≠ 0}`
  -- whose unique maximizer on `P1' = {x ∈ P1 | ∀ k, v k = 0 → x k = 0}` is `v`.
  let tightSig : Finset (Sig n m) := Finset.univ.filter fun s =>
    (∃ X : Submodule K (Fin n → K),
      (∀ l, Module.finrank K (S l ⊓ X : Submodule K (Fin n → K)) = (s.1 l).val) ∧
      Module.finrank K X = s.2.val) ∧
    (A *ᵥ v) (Sum.inl s) = b (Sum.inl s)
  let c0 : Fin m → ℕ := fun k =>
    if v k = 0 then 0
    else (∑ s ∈ tightSig, (s.1 k).val) + (if v k = 1 then 1 else 0)
  let c0R : Fin m → ℝ := fun k => (c0 k : ℝ)
  let P1' : Set (Fin m → ℝ) := {x ∈ P1 | ∀ k, v k = 0 → x k = 0}
  have hv_mem' : v ∈ P1' := ⟨hv.1, fun _ h => h⟩
  have hc0_max : ∀ x ∈ P1', c0R ⬝ᵥ x ≤ c0R ⬝ᵥ v ∧ (c0R ⬝ᵥ x = c0R ⬝ᵥ v → x = v) := by
    intro x ⟨hxP, hxZ⟩
    have hx_le : A *ᵥ x ≤ b := (matP1_mulVec_le_iff S x).mpr hxP
    have hsum_sig : ∀ y ∈ P1',
        c0R ⬝ᵥ y = (∑ s ∈ tightSig, (A *ᵥ y) (Sum.inl s)) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin m => v k = 1), y k := fun y ⟨_, hyZ⟩ => by
      dsimp only [c0R, dotProduct]
      have h1 : ∀ k : Fin m, (c0 k : ℝ) * y k =
          (∑ s ∈ tightSig, ((s.1 k).val : ℝ) * y k) + (if v k = 1 then y k else 0) := fun k => by
        dsimp only [c0]
        by_cases h0 : v k = 0
        · simp [h0, hyZ k h0]
        · simp only [h0, ↓reduceIte, Nat.cast_add, Nat.cast_sum, add_mul, Finset.sum_mul]
          congr 1; split_ifs <;> simp
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hex := (Finset.mem_filter.mp hs).2.1
        simp only [A, matP1, Matrix.mulVec, dotProduct, Matrix.of_apply, hex, ↓reduceDIte]
      · simp [Finset.sum_filter]
    have hsig_le : ∀ s ∈ tightSig, (A *ᵥ x) (Sum.inl s) ≤ (A *ᵥ v) (Sum.inl s) := fun s hs => by
      rw [(Finset.mem_filter.mp hs).2.2]; exact hx_le (Sum.inl s)
    have hone_le : ∀ k ∈ Finset.univ.filter (fun k : Fin m => v k = 1), x k ≤ v k := fun k hk => by
      rw [(Finset.mem_filter.mp hk).2]; exact (hxP.2 k).2
    have hle1 : ∑ s ∈ tightSig, (A *ᵥ x) (Sum.inl s) ≤ ∑ s ∈ tightSig, (A *ᵥ v) (Sum.inl s) :=
      Finset.sum_le_sum hsig_le
    have hle2 : ∑ k ∈ Finset.univ.filter (fun k : Fin m => v k = 1), x k ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin m => v k = 1), v k :=
      Finset.sum_le_sum hone_le
    rw [hsum_sig x ⟨hxP, hxZ⟩, hsum_sig v hv_mem']
    refine ⟨by linarith, fun heq => ?_⟩
    have heq1 : ∑ s ∈ tightSig, (A *ᵥ x) (Sum.inl s) = ∑ s ∈ tightSig, (A *ᵥ v) (Sum.inl s) := by
      linarith
    have heq2 : ∑ k ∈ Finset.univ.filter (fun k : Fin m => v k = 1), x k =
        ∑ k ∈ Finset.univ.filter (fun k : Fin m => v k = 1), v k := by linarith
    have hall_sig : ∀ s ∈ tightSig, (A *ᵥ x) (Sum.inl s) = (A *ᵥ v) (Sum.inl s) :=
      (Finset.sum_eq_sum_iff_of_le hsig_le).mp heq1
    have hall_one : ∀ k ∈ Finset.univ.filter (fun k : Fin m => v k = 1), x k = v k :=
      (Finset.sum_eq_sum_iff_of_le hone_le).mp heq2
    have hsub0 : x - v = 0 := htight_inj (x - v) fun r hr => by
      rw [Matrix.mulVec_sub, Pi.sub_apply, sub_eq_zero]
      rcases r with s | k | k
      · by_cases hex : ∃ X : Submodule K (Fin n → K),
            (∀ l, Module.finrank K (S l ⊓ X : Submodule K (Fin n → K)) = (s.1 l).val) ∧
            Module.finrank K X = s.2.val
        · exact hall_sig s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex, hr⟩)
        · simp [A, matP1, Matrix.mulVec, dotProduct, hex]
      · have hv0 : v k = 0 := by
          simp only [A, b, matP1, rhsP1, Matrix.mulVec, dotProduct, Matrix.of_apply] at hr
          rw [Finset.sum_eq_single k] at hr
          · simp at hr; linarith
          · intro l _ hlk; simp [hlk]
          · intro hn; exact (hn (Finset.mem_univ k)).elim
        have hx0 : x k = 0 := hxZ k hv0
        simp only [A, matP1, Matrix.mulVec, dotProduct, Matrix.of_apply]
        rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
        · simp [hx0, hv0]
        · intro l _ hlk; simp [hlk]
        · intro hn; exact (hn (Finset.mem_univ k)).elim
        · intro l _ hlk; simp [hlk]
        · intro hn; exact (hn (Finset.mem_univ k)).elim
      · have hv1 : v k = 1 := by
          simp only [A, b, matP1, rhsP1, Matrix.mulVec, dotProduct, Matrix.of_apply] at hr
          rw [Finset.sum_eq_single k] at hr
          · simp only [↓reduceIte, one_mul] at hr; exact hr
          · intro l _ hlk; simp [hlk]
          · intro hn; exact (hn (Finset.mem_univ k)).elim
        have hx1 : x k = v k := hall_one k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩)
        simp only [A, matP1, Matrix.mulVec, dotProduct, Matrix.of_apply]
        rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
        · simp [hx1]
        · intro l _ hlk; simp [hlk]
        · intro hn; exact (hn (Finset.mem_univ k)).elim
        · intro l _ hlk; simp [hlk]
        · intro hn; exact (hn (Finset.mem_univ k)).elim
    exact sub_eq_zero.mp hsub0
  -- Step 3: Perturb `M * c0 + e_{k₀}` and take a compact subsequence to prove `2 * v k₀ ∈ ℤ`.
  have hP1'_compact : IsCompact P1' := by
    have hclosed : IsClosed {x : Fin m → ℝ | ∀ k, v k = 0 → x k = 0} := by
      have heq : {x : Fin m → ℝ | ∀ k, v k = 0 → x k = 0} =
          ⋂ k : Fin m, ⋂ _h : v k = 0, {x : Fin m → ℝ | x k = 0} := by
        ext x; simp
      rw [heq]
      exact isClosed_iInter fun k => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply k) continuous_const
    exact (isCompact_primalPolytope S).inter_right hclosed
  intro k₀
  by_cases hvk0 : v k₀ = 0
  · exact Or.inl hvk0
  · let cA (M : ℕ) : Fin m → ℕ := fun k => M * c0 k
    let cB (M : ℕ) : Fin m → ℕ := fun k => M * c0 k + if k = k₀ then 1 else 0
    have hzero_pres : ∀ (x : Fin m → ℝ), x ∈ P1 →
        let x' : Fin m → ℝ := fun k => if v k = 0 then 0 else x k
        x' ∈ P1' ∧ ∀ (c : Fin m → ℕ), (∀ k, v k = 0 → c k = 0) →
          primalObj (fun k => (c k : ℝ)) x' = primalObj (fun k => (c k : ℝ)) x := by
      intro x hx x'
      refine ⟨⟨⟨fun X => ?_, fun k => ?_⟩, fun k hk => by simp [x', hk]⟩, fun c hcZ => ?_⟩
      · refine (Finset.sum_le_sum fun k _ => ?_).trans (hx.1 X)
        dsimp only [x']; split_ifs
        · simp only [zero_mul]; exact mul_nonneg (hx.2 k).1 (Nat.cast_nonneg _)
        · exact le_rfl
      · dsimp only [x']; split_ifs
        · exact ⟨le_rfl, zero_le_one⟩
        · exact hx.2 k
      · rw [primalObj_eq_sum, primalObj_eq_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [x']; split_ifs with h0
        · simp [hcZ k h0]
        · rfl
    have htauA : ∀ M : ℕ, tauStar S (fun k => (cA M k : ℝ)) (fun _ => 1) =
        (M : ℝ) * (c0R ⬝ᵥ v) := fun M => by
      have hge : (M : ℝ) * (c0R ⬝ᵥ v) ≤ tauStar S (fun k => (cA M k : ℝ)) (fun _ => 1) := by
        have h1 := primalObj_le_tauStar (S := S) (c := fun k => (cA M k : ℝ))
          (u := fun _ => 1) (fun _ => zero_le_one) hv.1
        have hobj : primalObj (fun k => (cA M k : ℝ)) v = (M : ℝ) * (c0R ⬝ᵥ v) := by
          rw [primalObj_eq_sum]; dsimp only [cA, c0R, dotProduct]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by push_cast; ring
        rwa [hobj] at h1
      obtain ⟨xA, hxA, hobjA⟩ := (tauStar_isGreatest_primal S (fun k => (cA M k : ℝ))
        (fun _ => 1) (fun _ => zero_le_one)).1
      have hpr := hzero_pres xA hxA
      have hle : tauStar S (fun k => (cA M k : ℝ)) (fun _ => 1) ≤ (M : ℝ) * (c0R ⬝ᵥ v) := by
        rw [← hobjA, ← hpr.2 (cA M) (fun k hk => by simp [cA, c0, hk])]
        have hobj' : primalObj (fun k => (cA M k : ℝ)) (fun k => if v k = 0 then 0 else xA k) =
            (M : ℝ) * (c0R ⬝ᵥ fun k => if v k = 0 then 0 else xA k) := by
          rw [primalObj_eq_sum]; dsimp only [cA, c0R, dotProduct]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by push_cast; ring
        rw [hobj']
        exact mul_le_mul_of_nonneg_left (hc0_max _ hpr.1).1 (Nat.cast_nonneg M)
      exact le_antisymm hle hge
    have hex_w : ∀ M : ℕ, ∃ w ∈ P1',
        primalObj (fun k => (cB M k : ℝ)) w = tauStar S (fun k => (cB M k : ℝ)) (fun _ => 1) := by
      intro M
      obtain ⟨xB, hxB, hobjB⟩ := (tauStar_isGreatest_primal S (fun k => (cB M k : ℝ))
        (fun _ => 1) (fun _ => zero_le_one)).1
      have hpr := hzero_pres xB hxB
      refine ⟨_, hpr.1, ?_⟩
      rw [hpr.2 (cB M) (fun k hk => by
        have hne : k ≠ k₀ := fun h => hvk0 (h ▸ hk)
        simp [cB, c0, hk, hne]), hobjB]
    choose w hw_mem hw_opt using hex_w
    let a : ℕ → ℝ := fun M =>
      tauStar S (fun k => (cB M k : ℝ)) (fun _ => 1) -
      tauStar S (fun k => (cA M k : ℝ)) (fun _ => 1)
    have ha_bounds : ∀ M : ℕ, v k₀ ≤ a M ∧ a M ≤ w M k₀ := fun M => by
      have hobjB_eq : ∀ y : Fin m → ℝ,
          primalObj (fun k => (cB M k : ℝ)) y = (M : ℝ) * (c0R ⬝ᵥ y) + y k₀ := fun y => by
        rw [primalObj_eq_sum]; dsimp only [cB, c0R, dotProduct]
        have h1 : ∀ k : Fin m, ((M * c0 k + if k = k₀ then 1 else 0 : ℕ) : ℝ) * y k =
            (M : ℝ) * ((c0 k : ℝ) * y k) + (if k = k₀ then y k₀ else 0) := fun k => by
          push_cast; split_ifs with h <;> subst_vars <;> ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
      have hv_leB : primalObj (fun k => (cB M k : ℝ)) v ≤
          tauStar S (fun k => (cB M k : ℝ)) (fun _ => 1) :=
        primalObj_le_tauStar (fun _ => zero_le_one) hv.1
      rw [hobjB_eq v] at hv_leB
      have hw_eq := hw_opt M
      rw [hobjB_eq (w M)] at hw_eq
      have hle_c0 : (M : ℝ) * (c0R ⬝ᵥ w M) ≤ (M : ℝ) * (c0R ⬝ᵥ v) :=
        mul_le_mul_of_nonneg_left (hc0_max (w M) (hw_mem M)).1 (Nat.cast_nonneg M)
      dsimp only [a]; rw [htauA M, ← hw_eq]
      exact ⟨by linarith, by linarith⟩
    have hc0_gap : ∀ M : ℕ, 1 ≤ M → 0 ≤ c0R ⬝ᵥ v - c0R ⬝ᵥ w M ∧
        c0R ⬝ᵥ v - c0R ⬝ᵥ w M ≤ 1 / (M : ℝ) := fun M hM => by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hobjB_eq : ∀ y : Fin m → ℝ,
          primalObj (fun k => (cB M k : ℝ)) y = (M : ℝ) * (c0R ⬝ᵥ y) + y k₀ := fun y => by
        rw [primalObj_eq_sum]; dsimp only [cB, c0R, dotProduct]
        have h1 : ∀ k : Fin m, ((M * c0 k + if k = k₀ then 1 else 0 : ℕ) : ℝ) * y k =
            (M : ℝ) * ((c0 k : ℝ) * y k) + (if k = k₀ then y k₀ else 0) := fun k => by
          push_cast; split_ifs with h <;> subst_vars <;> ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
      have hv_leB : (M : ℝ) * (c0R ⬝ᵥ v) + v k₀ ≤ (M : ℝ) * (c0R ⬝ᵥ w M) + w M k₀ := by
        rw [← hobjB_eq v, ← hobjB_eq (w M), hw_opt M]
        exact primalObj_le_tauStar (fun _ => zero_le_one) hv.1
      have hw1 : w M k₀ ≤ 1 := ((hw_mem M).1.2 k₀).2
      have hv0 : 0 ≤ v k₀ := (hv.1.2 k₀).1
      refine ⟨sub_nonneg.mpr (hc0_max (w M) (hw_mem M)).1, ?_⟩
      rw [le_div_iff₀ hM_pos]
      linarith
    obtain ⟨wStar, hwStar_mem, φ, hφ_mono, hφ_lim⟩ :=
      hP1'_compact.tendsto_subseq (fun M => hw_mem M)
    have hc0_cont : Continuous (fun y : Fin m → ℝ => c0R ⬝ᵥ y) :=
      continuous_dotProduct_right c0R
    have hlim_c0 : Tendsto (fun r => c0R ⬝ᵥ w (φ r)) atTop (𝓝 (c0R ⬝ᵥ wStar)) :=
      (hc0_cont.tendsto wStar).comp hφ_lim
    have hlim_v : Tendsto (fun r => c0R ⬝ᵥ w (φ r)) atTop (𝓝 (c0R ⬝ᵥ v)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨max 1 N, fun r hr => ?_⟩
      have hφ_ge : max 1 N ≤ φ r := le_trans hr (hφ_mono.id_le r)
      have hφ1 : 1 ≤ φ r := le_trans (le_max_left 1 N) hφ_ge
      have hφN : N ≤ φ r := le_trans (le_max_right 1 N) hφ_ge
      have hgap := hc0_gap (φ r) hφ1
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hgap.1])]
      have hφ_pos : (0 : ℝ) < (φ r : ℝ) := by exact_mod_cast (by omega : 0 < φ r)
      have h1_lt : 1 / (φ r : ℝ) < ε := by
        rw [div_lt_iff₀ hφ_pos]
        have hN_le : (N : ℝ) ≤ (φ r : ℝ) := by exact_mod_cast hφN
        have h1 : 1 < ε * (N : ℝ) := by rwa [div_lt_iff₀ hε, mul_comm] at hN
        nlinarith
      linarith [hgap.2]
    have hwStar_eq : wStar = v :=
      (hc0_max wStar hwStar_mem).2 (tendsto_nhds_unique hlim_c0 hlim_v)
    have hwk0_lim : Tendsto (fun r => w (φ r) k₀) atTop (𝓝 (v k₀)) := by
      have := ((continuous_apply k₀).tendsto wStar).comp hφ_lim
      rwa [hwStar_eq] at this
    have ha_lim : Tendsto (fun r => a (φ r)) atTop (𝓝 (v k₀)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hwk0_lim
        (fun r => (ha_bounds (φ r)).1) (fun r => (ha_bounds (φ r)).2)
    have h2a_lim : Tendsto (fun r => 2 * a (φ r)) atTop (𝓝 (2 * v k₀)) :=
      (tendsto_const_nhds.mul ha_lim)
    have h2a_int : ∀ M : ℕ, ∃ z : ℤ, 2 * a M = (z : ℝ) := fun M => by
      obtain ⟨tB, htB⟩ := two_mul_tauStar_eq_nat_of_dim_two hdim2 (cB M)
      obtain ⟨tA, htA⟩ := two_mul_tauStar_eq_nat_of_dim_two hdim2 (cA M)
      refine ⟨(tB : ℤ) - (tA : ℤ), ?_⟩
      dsimp only [a]; push_cast; linarith
    choose zA hzA using h2a_int
    rw [Metric.tendsto_atTop] at h2a_lim
    obtain ⟨R, hR⟩ := h2a_lim (1 / 4) (by norm_num)
    have hconst : ∀ r ≥ R, zA (φ r) = zA (φ R) := fun r hr => by
      have h1 := hR r hr
      have h2 := hR R le_rfl
      rw [Real.dist_eq, hzA (φ r)] at h1
      rw [Real.dist_eq, hzA (φ R)] at h2
      have hdiff : |((zA (φ r) - zA (φ R) : ℤ) : ℝ)| < 1 := by
        push_cast
        have htri := abs_sub_le ((zA (φ r) : ℝ)) (2 * v k₀) ((zA (φ R) : ℝ))
        rw [abs_sub_comm (2 * v k₀)] at htri
        linarith
      have hdiffZ : |zA (φ r) - zA (φ R)| < 1 := by exact_mod_cast hdiff
      have hbounds := abs_lt.mp hdiffZ
      omega
    have h2v_eq : 2 * v k₀ = (zA (φ R) : ℝ) := by
      have hev : ∀ᶠ r in atTop, 2 * a (φ r) = (zA (φ R) : ℝ) :=
        Filter.eventually_atTop.mpr ⟨R, fun r hr => by rw [hzA (φ r), hconst r hr]⟩
      have hlim_c : Tendsto (fun r => 2 * a (φ r)) atTop (𝓝 (zA (φ R) : ℝ)) :=
        tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
      have h2a_lim' : Tendsto (fun r => 2 * a (φ r)) atTop (𝓝 (2 * v k₀)) :=
        tendsto_const_nhds.mul ha_lim
      exact tendsto_nhds_unique h2a_lim' hlim_c
    have hv0 : 0 ≤ v k₀ := (hv.1.2 k₀).1
    have hv1 : v k₀ ≤ 1 := (hv.1.2 k₀).2
    have hz_ge : (0 : ℤ) ≤ zA (φ R) := by
      have : ((0 : ℤ) : ℝ) ≤ (zA (φ R) : ℝ) := by rw [Int.cast_zero, ← h2v_eq]; linarith
      exact_mod_cast this
    have hz_le : zA (φ R) ≤ 2 := by
      have : (zA (φ R) : ℝ) ≤ ((2 : ℤ) : ℝ) := by rw [Int.cast_ofNat, ← h2v_eq]; linarith
      exact_mod_cast this
    have hcases : zA (φ R) = 0 ∨ zA (φ R) = 1 ∨ zA (φ R) = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · left; rw [h0, Int.cast_zero] at h2v_eq; linarith
    · right; left; rw [h1, Int.cast_one] at h2v_eq; linarith
    · right; right; rw [h2, Int.cast_ofNat] at h2v_eq; linarith

/-- Existence of a half-integral minimizer of coordinate `k` over any nonempty face
`F = {x ∈ P_1 | ∑ x = τ* ∧ ∀ i, x i ≤ u i}` of `P_1`. -/
theorem exists_halfIntegral_coord_min_on_face {S : Fin m → Submodule K (Fin n → K)}
    (hdim2 : ∀ k, Module.finrank K (S k) = 2) {u : Fin m → ℝ}
    {F : Set (Fin m → ℝ)}
    (hF_def : F = {x : Fin m → ℝ | IsPrimalFeasible S (fun _ => 1) x ∧
      primalObj (fun _ => 1) x = tauStarUnweighted S ∧ ∀ i : Fin m, x i ≤ u i})
    (hF_ne : F.Nonempty) (hF_face : IsFace {x | IsPrimalFeasible S (fun _ => 1) x} F)
    (k : Fin m) :
    ∃ v ∈ F, (∀ x ∈ F, v k ≤ x k) ∧ (v k = 0 ∨ v k = 1 / 2 ∨ v k = 1) := by
  classical
  -- Express `F` as a finite linear system `AF *ᵥ x ≤ bF` (appending `-∑ x ≤ -τ*` and `x_i ≤ u_i`).
  let RowF := (Sig n m ⊕ Fin m ⊕ Fin m) ⊕ Unit ⊕ Fin m
  let AF : Matrix RowF (Fin m) ℝ := Matrix.of fun row j =>
    match row with
    | Sum.inl r => matP1 S r j
    | Sum.inr (Sum.inl ()) => -1
    | Sum.inr (Sum.inr i) => if j = i then 1 else 0
  let bF : RowF → ℝ := fun row =>
    match row with
    | Sum.inl r => rhsP1 S r
    | Sum.inr (Sum.inl ()) => -tauStarUnweighted S
    | Sum.inr (Sum.inr i) => u i
  have hF_iff : ∀ x : Fin m → ℝ, AF *ᵥ x ≤ bF ↔ x ∈ F := by
    intro x
    rw [hF_def]
    constructor
    · intro hle
      have hP1 : IsPrimalFeasible S (fun _ => 1) x :=
        (matP1_mulVec_le_iff S x).mp (fun r => hle (Sum.inl r))
      have hge : tauStarUnweighted S ≤ primalObj (fun _ => 1) x := by
        have h := hle (Sum.inr (Sum.inl ()))
        simp only [AF, bF, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul, one_mul,
          Finset.sum_neg_distrib] at h
        rw [primalObj_eq_sum]; simp only [one_mul]; linarith
      have hle_tau : primalObj (fun _ => 1) x ≤ tauStarUnweighted S :=
        primalObj_le_tauStar (fun _ => zero_le_one) hP1
      refine ⟨hP1, le_antisymm hle_tau hge, fun i => ?_⟩
      have h := hle (Sum.inr (Sum.inr i))
      simp only [AF, bF, Matrix.mulVec, dotProduct, Matrix.of_apply] at h
      rw [Finset.sum_eq_single i] at h
      · simpa using h
      · intro j _ hji; simp [hji]
      · intro hn; exact (hn (Finset.mem_univ i)).elim
    · rintro ⟨hP1, hsum, hu⟩ row
      rcases row with r | ⟨⟩ | i
      · exact (matP1_mulVec_le_iff S x).mpr hP1 r
      · simp only [AF, bF, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul, one_mul,
          Finset.sum_neg_distrib]
        rw [primalObj_eq_sum] at hsum; simp only [one_mul] at hsum; linarith
      · simp only [AF, bF, Matrix.mulVec, dotProduct, Matrix.of_apply]
        rw [Finset.sum_eq_single i]
        · simpa using hu i
        · intro j _ hji; simp [hji]
        · intro hn; exact (hn (Finset.mem_univ i)).elim
  have hF_compact : IsCompact F := by
    have hclosed : IsClosed F := by
      have heq : F = ⋂ r : RowF, {x : Fin m → ℝ | (AF *ᵥ x) r ≤ bF r} := by
        ext x; simp only [← hF_iff, Set.mem_iInter, Set.mem_ofPred_eq]; rfl
      rw [heq]
      refine isClosed_iInter fun r => isClosed_le ?_ continuous_const
      exact continuous_dotProduct_right (AF r)
    exact (isCompact_primalPolytope S).of_isClosed_subset hclosed hF_face.1
  let ek : Fin m → ℝ := fun j => if j = k then 1 else 0
  have hek_dot : ∀ x : Fin m → ℝ, ek ⬝ᵥ x = x k := fun x => by
    simp only [ek, dotProduct]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro hn; exact (hn (Finset.mem_univ k)).elim
  obtain ⟨x0, hx0_mem, hx0_min⟩ :=
    hF_compact.exists_isMinOn hF_ne (continuous_apply k).continuousOn
  have hneg : ∀ j : Fin m, ∃ idx : RowF, (∀ l, AF idx l = if l = j then -1 else 0) ∧ bF idx = 0 :=
    fun j => ⟨Sum.inl (Sum.inr (Sum.inl j)), fun l => rfl, rfl⟩
  obtain ⟨v, rows, hv_le, hv_val, hv_tight, hdet_ne⟩ := exists_opt_vertex AF bF ek hneg
    ((hF_iff x0).mpr hx0_mem)
    (fun x hx => by rw [hek_dot, hek_dot]; exact hx0_min ((hF_iff x).mp hx))
  have hv_mem : v ∈ F := (hF_iff v).mp hv_le
  have hv_ext_F : IsExtremePoint F v := by
    refine ⟨hv_mem, fun x hx y hy t ht0 ht1 hcomb => ?_⟩
    have hx_le := (hF_iff x).mpr hx
    have hy_le := (hF_iff y).mpr hy
    have hdiff0 : (AF.submatrix rows id) *ᵥ (x - v) = 0 := by
      funext i
      have hti := hv_tight i
      have hxi := hx_le (rows i)
      have hyi := hy_le (rows i)
      have hlin : (1 - t) * (AF *ᵥ x) (rows i) + t * (AF *ᵥ y) (rows i) = bF (rows i) := by
        have h := congrFun (congrArg (AF *ᵥ ·) hcomb) (rows i)
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hti] at h
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
      have hxeq : (AF *ᵥ x) (rows i) = bF (rows i) := by nlinarith
      have : (AF *ᵥ (x - v)) (rows i) = 0 := by rw [Matrix.mulVec_sub]; simp [hxeq, hti]
      simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using this
    have hunit : IsUnit (AF.submatrix rows id).det := isUnit_iff_ne_zero.mpr hdet_ne
    have hinv := congrArg ((AF.submatrix rows id)⁻¹ *ᵥ ·) hdiff0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
    have hxv : x = v := sub_eq_zero.mp hinv
    have hyv : y = v := by
      ext j
      have hj := congrFun hcomb j
      rw [hxv] at hj
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
      nlinarith
    exact ⟨hxv, hyv⟩
  have hv_ext_P1 := isExtremePoint_of_isFace hF_face hv_ext_F
  refine ⟨v, hv_mem, fun x hx => ?_, extreme_point_half_integral hdim2 hv_ext_P1 k⟩
  have h1 : ek ⬝ᵥ v = ek ⬝ᵥ x0 := hv_val
  rw [hek_dot, hek_dot] at h1
  rw [h1]
  exact hx0_min hx

end PrimalHalfIntegrality

end Papers.arxiv_2608_13972
