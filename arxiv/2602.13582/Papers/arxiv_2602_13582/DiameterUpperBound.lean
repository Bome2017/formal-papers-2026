module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sean Eberhard and Luca Sabatini,
"Expanding groups with large diameter", arXiv:2602.13582 (v1),
https://arxiv.org/abs/2602.13582. Original paper copyright (c) 2026 Sean Eberhard and
Luca Sabatini, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2602_13582.DiameterLowerBound

import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.GroupTheory.Perm.Fin

/-!
# Word-Length Upper Bounds and Counterexamples to `⌊pn / 2⌋` (`arXiv:2602.13582v1`)

Formalizes the adjacent-difference basis of `deletedPermSubmodule n p`, explicit word-length
upper bounds `(n - 1) ⌊p / 2⌋ + 2n + n³` and `⌊p / 2⌋ + 1` (for `n = 2`) in the Cayley graph
`Cay(G_{n, p}, Y)`, and explicit counterexamples showing that `diam(Cay(G_{n, p}, Y))` can be
strictly smaller than `⌊pn / 2⌋` (`diam_largeDiamGenFinset_lt_half_mul_of_gt`,
`not_diam_largeDiamGenFinset_ge_half_mul`) from Sean Eberhard and Luca Sabatini,
*Expanding groups with large diameter* (`arXiv:2602.13582v1`).
-/

namespace Papers.arxiv_2602_13582

open scoped BigOperators Papers.arxiv_2602_13582

public section

/-! ### Adjacent-Difference Basis of the Deleted Permutation Submodule -/

private lemma finRotate_zero_eq_one {n : ℕ} (hn : 2 ≤ n) :
    finRotate n ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  subst hm
  exact finRotate_of_lt (n := m + 1) (k := 0) (by omega)

private lemma finRotate_pow_apply_zero {n : ℕ} (hn : 2 ≤ n) :
    ∀ {k : ℕ} (hk : k < n), ((finRotate n ^ k : Equiv.Perm (Fin n)) ⟨0, by omega⟩) = ⟨k, hk⟩
  | 0, _ => by simp
  | k + 1, hk => by
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    subst hm
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_pow_apply_zero (by omega) (by omega)]
    exact finRotate_of_lt (by omega)

private lemma finRotate_pow_apply_one {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : k + 1 < n) :
    ((finRotate n ^ k : Equiv.Perm (Fin n)) ⟨1, by omega⟩) = ⟨k + 1, hk⟩ := by
  rw [← finRotate_zero_eq_one hn, ← Equiv.Perm.mul_apply, ← pow_succ,
    finRotate_pow_apply_zero hn hk]

private def adjDiffVec (n p : ℕ) (k : Fin (n - 1)) : deletedPermSubmodule n p :=
  Multiplicative.toAdd
    (deletedPermMulAction n p (finRotate n ^ k.1)
      (Multiplicative.ofAdd (stdDiffVec n p)))

private lemma adjDiffVec_coe_apply {n p : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) (i : Fin n) :
    (adjDiffVec n p k : Fin n → ZMod p) i =
      if (i : ℕ) = k.1 then 1 else if (i : ℕ) = k.1 + 1 then -1 else 0 := by
  change (Multiplicative.toAdd
    (deletedPermMulAction n p (finRotate n ^ k.1)
      (Multiplicative.ofAdd (stdDiffVec n p)))).1 i = _
  rw [toAdd_deletedPermMulAction_coe_apply, toAdd_ofAdd, stdDiffVec_coe_apply]
  simp only [hn, ↓reduceIte]
  let ρ : Equiv.Perm (Fin n) := finRotate n ^ k.1
  have hρ0 : ρ ⟨0, by omega⟩ = ⟨k.1, by omega⟩ := finRotate_pow_apply_zero hn (by omega)
  have hρ1 : ρ ⟨1, by omega⟩ = ⟨k.1 + 1, by omega⟩ := finRotate_pow_apply_one hn (by omega)
  have hiff0 : ((ρ⁻¹ i : Fin n) : ℕ) = 0 ↔ (i : ℕ) = k.1 :=
    ⟨fun h ↦ by
        have hi0 : ρ⁻¹ i = ⟨0, by omega⟩ := Fin.ext h
        have hi : i = ρ ⟨0, by omega⟩ := by rw [← hi0]; simp
        rw [hi, hρ0],
      fun h ↦ by have hi : i = ⟨k.1, by omega⟩ := Fin.ext h; rw [hi, ← hρ0]; simp⟩
  have hiff1 : ((ρ⁻¹ i : Fin n) : ℕ) = 1 ↔ (i : ℕ) = k.1 + 1 :=
    ⟨fun h ↦ by
        have hi1 : ρ⁻¹ i = ⟨1, by omega⟩ := Fin.ext h
        have hi : i = ρ ⟨1, by omega⟩ := by rw [← hi1]; simp
        rw [hi, hρ1],
      fun h ↦ by have hi : i = ⟨k.1 + 1, by omega⟩ := Fin.ext h; rw [hi, ← hρ1]; simp⟩
  by_cases h0 : (i : ℕ) = k.1
  · rw [ite_eq_left (hiff0.mpr h0), ite_eq_left h0]
  · by_cases h1 : (i : ℕ) = k.1 + 1
    · rw [ite_eq_right (mt hiff0.mp h0), ite_eq_left (hiff1.mpr h1), ite_eq_right h0,
        ite_eq_left h1]
    · rw [ite_eq_right (mt hiff0.mp h0), ite_eq_right (mt hiff1.mp h1), ite_eq_right h0,
        ite_eq_right h1]

private lemma sum_fin_eq_sum_pred_add_last' {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (f : Fin n → M) :
    ∑ i : Fin n, f i = (∑ k : Fin (n - 1), f ⟨k.1, by omega⟩) + f ⟨n - 1, by omega⟩ := by
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel hn)
  rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
  congr 1

private lemma eq_sum_zsmul_adjDiffVec {n p : ℕ} (hn : 2 ≤ n)
    (u : deletedPermSubmodule n p) (a : Fin (n - 1) → ℤ)
    (ha : ∀ k : Fin (n - 1), (a k : ZMod p) = ∑ j : Fin (k.1 + 1), u.1 ⟨j.1, by omega⟩) :
    u = ∑ k : Fin (n - 1), a k • adjDiffVec n p k := by
  ext i
  have hcoe :
      ((∑ k : Fin (n - 1), a k • adjDiffVec n p k : deletedPermSubmodule n p) :
        Fin n → ZMod p) i =
        ∑ k : Fin (n - 1), (a k : ZMod p) * (adjDiffVec n p k : Fin n → ZMod p) i := by
    simp
  rw [hcoe]
  simp_rw [adjDiffVec_coe_apply hn]
  have hterm : ∀ k : Fin (n - 1),
      (a k : ZMod p) *
          (if (i : ℕ) = k.1 then (1 : ZMod p) else if (i : ℕ) = k.1 + 1 then -1 else 0) =
        (if (i : ℕ) = k.1 then (a k : ZMod p) else 0) -
          (if (i : ℕ) = k.1 + 1 then (a k : ZMod p) else 0) := fun k ↦ by
    by_cases h0 : (i : ℕ) = k.1
    · have h1 : (i : ℕ) ≠ k.1 + 1 := by omega
      rw [ite_eq_left h0, ite_eq_left h0, ite_eq_right h1]; simp
    · by_cases h1 : (i : ℕ) = k.1 + 1
      · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h0, ite_eq_left h1]; simp
      · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h0, ite_eq_right h1]; simp
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hsum1 :
      (∑ k : Fin (n - 1), if (i : ℕ) = k.1 then (a k : ZMod p) else 0) =
        if hi : (i : ℕ) < n - 1 then (a ⟨i.1, hi⟩ : ZMod p) else 0 := by
    split_ifs with hi
    · have hiff : ∀ k : Fin (n - 1), ((i : ℕ) = k.1) ↔ k = ⟨i.1, hi⟩ :=
        fun k ↦ ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by rw [h]⟩
      simp [hiff]
    · exact Finset.sum_eq_zero fun k _ ↦ by simp [show (i : ℕ) ≠ k.1 by omega]
  have hsum2 :
      (∑ k : Fin (n - 1), if (i : ℕ) = k.1 + 1 then (a k : ZMod p) else 0) =
        if hi0 : 0 < (i : ℕ) then (a ⟨i.1 - 1, by omega⟩ : ZMod p) else 0 := by
    split_ifs with hi0
    · have hiff : ∀ k : Fin (n - 1), ((i : ℕ) = k.1 + 1) ↔ k = ⟨i.1 - 1, by omega⟩ :=
        fun k ↦ ⟨fun h ↦ Fin.ext (by dsimp; omega), fun h ↦ by rw [h]; dsimp; omega⟩
      simp [hiff]
    · exact Finset.sum_eq_zero fun k _ ↦ by simp [show (i : ℕ) ≠ k.1 + 1 by omega]
  rw [hsum1, hsum2]
  by_cases hi0 : (i : ℕ) = 0
  · have hi_lt : (i : ℕ) < n - 1 := by omega
    have hi_npos : ¬ 0 < (i : ℕ) := by omega
    let k₀ : Fin (n - 1) := ⟨0, by omega⟩
    have hk_eq : (⟨i.1, hi_lt⟩ : Fin (n - 1)) = k₀ := Fin.ext hi0
    simp only [hi_lt, ↓reduceDIte, hi_npos, sub_zero, hk_eq]
    rw [ha k₀, Fin.sum_univ_one]
    exact congrArg u.1 (Fin.ext hi0)
  · have hi_pos : 0 < (i : ℕ) := by omega
    by_cases hi_lt : (i : ℕ) < n - 1
    · simp only [hi_lt, hi_pos, ↓reduceDIte, ha]
      let e : Fin ((i : ℕ) - 1 + 1) ≃ Fin i.1 := finCongr (by omega)
      have hprev :
          (∑ j : Fin ((i : ℕ) - 1 + 1), u.1 ⟨j.1, by omega⟩) =
            ∑ j : Fin i.1, u.1 ⟨j.1, by omega⟩ := by
        rw [← Equiv.sum_comp e]; rfl
      rw [hprev, Fin.sum_univ_castSucc]
      dsimp
      ring
    · have hi_last : (i : ℕ) = n - 1 := by omega
      simp only [hi_lt, hi_pos, ↓reduceDIte, zero_sub, ha]
      have hu0 : ∑ j : Fin n, u.1 j = 0 := mem_deletedPermSubmodule_iff.mp u.2
      rw [sum_fin_eq_sum_pred_add_last' (by omega : 1 ≤ n)] at hu0
      let e : Fin ((i : ℕ) - 1 + 1) ≃ Fin (n - 1) := finCongr (by omega)
      have hprev :
          (∑ j : Fin ((i : ℕ) - 1 + 1), u.1 ⟨j.1, by omega⟩) =
            ∑ j : Fin (n - 1), u.1 ⟨j.1, by omega⟩ := by
        rw [← Equiv.sum_comp e]; rfl
      rw [hprev, congrArg u.1 (Fin.ext hi_last : i = ⟨n - 1, by omega⟩)]
      exact eq_neg_of_add_eq_zero_right hu0

/-! ### Explicit Word-Length Upper Bounds and Counterexamples to `⌊pn / 2⌋` -/

private def mulCayleyMulLeftIso {G : Type*} [Group G] (s : Set G) (d : G) :
    SimpleGraph.mulCayley s ≃g SimpleGraph.mulCayley s where
  toEquiv := Equiv.mulLeft d
  map_rel_iff' := SimpleGraph.mulCayley_adj_mul_iff_right

private lemma dist_mulCayley_mul_left {G : Type*} [Group G] (s : Set G) (d u v : G) :
    (SimpleGraph.mulCayley s).dist (d * u) (d * v) = (SimpleGraph.mulCayley s).dist u v :=
  (mulCayleyMulLeftIso s d).dist_eq u v

private lemma dist_mulCayley_eq_dist_one {G : Type*} [Group G] (s : Set G) (g₁ g₂ : G) :
    (SimpleGraph.mulCayley s).dist g₁ g₂ = (SimpleGraph.mulCayley s).dist 1 (g₁⁻¹ * g₂) := by
  rw [← dist_mulCayley_mul_left s g₁⁻¹ g₁ g₂, inv_mul_cancel]

private lemma dist_mulCayley_one_inv {G : Type*} [Group G] (s : Set G) (x : G) :
    (SimpleGraph.mulCayley s).dist 1 x⁻¹ = (SimpleGraph.mulCayley s).dist 1 x := by
  rw [← dist_mulCayley_mul_left s x 1 x⁻¹, mul_one, mul_inv_cancel, SimpleGraph.dist_comm]

private lemma dist_mulCayley_one_mul_le {G : Type*} [Group G] {s : Set G}
    (hconn : (SimpleGraph.mulCayley s).Connected) (x y : G) :
    (SimpleGraph.mulCayley s).dist 1 (x * y) ≤
      (SimpleGraph.mulCayley s).dist 1 x + (SimpleGraph.mulCayley s).dist 1 y := by
  calc
    (SimpleGraph.mulCayley s).dist 1 (x * y)
        ≤ (SimpleGraph.mulCayley s).dist 1 x + (SimpleGraph.mulCayley s).dist x (x * y) :=
          hconn.dist_triangle
    _ = (SimpleGraph.mulCayley s).dist 1 x + (SimpleGraph.mulCayley s).dist (x * 1) (x * y) := by
          rw [mul_one]
    _ = (SimpleGraph.mulCayley s).dist 1 x + (SimpleGraph.mulCayley s).dist 1 y := by
          rw [dist_mulCayley_mul_left]

private lemma dist_mulCayley_one_le_one_of_mem {G : Type*} [Group G] {s : Set G}
    {x : G} (hx : x ∈ s) :
    (SimpleGraph.mulCayley s).dist 1 x ≤ 1 := by
  by_cases hx1 : x = 1
  · subst hx1; simp
  · have hadj : (SimpleGraph.mulCayley s).Adj 1 x :=
      (SimpleGraph.mulCayley_adj' s 1 x).mpr ⟨Ne.symm hx1, x, hx, Or.inl (one_mul x)⟩
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]

private lemma dist_mulCayley_one_pow_le {G : Type*} [Group G] {s : Set G}
    (hconn : (SimpleGraph.mulCayley s).Connected)
    {x : G} (hx : (SimpleGraph.mulCayley s).dist 1 x ≤ 1) :
    ∀ k : ℕ, (SimpleGraph.mulCayley s).dist 1 (x ^ k) ≤ k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ]
    exact (dist_mulCayley_one_mul_le hconn _ _).trans
      (Nat.add_le_add (dist_mulCayley_one_pow_le hconn hx k) hx)

private lemma dist_mulCayley_one_zpow_le_of_mem {G : Type*} [Group G] {s : Set G}
    (hconn : (SimpleGraph.mulCayley s).Connected) {x : G} (hx : x ∈ s) (m : ℤ) :
    (SimpleGraph.mulCayley s).dist 1 (x ^ m) ≤ m.natAbs := by
  have hx1 := dist_mulCayley_one_le_one_of_mem hx
  let k : ℕ := m.natAbs
  change (SimpleGraph.mulCayley s).dist 1 (x ^ m) ≤ k
  rcases Int.natAbs_eq m with hm | hm
  · rw [hm, zpow_natCast]
    exact dist_mulCayley_one_pow_le hconn hx1 k
  · rw [hm, zpow_neg, zpow_natCast, dist_mulCayley_one_inv]
    exact dist_mulCayley_one_pow_le hconn hx1 k

private lemma conj_zpow {G : Type*} [Group G] (c x : G) (m : ℤ) :
    (c * x * c⁻¹) ^ m = c * x ^ m * c⁻¹ :=
  (map_zpow (MulAut.conj c) x m).symm

private lemma dist_inl_largeDiamGenFinset_le {n p : ℕ} [NeZero p] (hn : 2 ≤ n)
    (u : deletedPermSubmodule n p) :
    (SimpleGraph.mulCayley
      (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).dist 1
        (SemidirectProduct.inl (Multiplicative.ofAdd u)) ≤
      (n - 1) * (p / 2) + 2 * (n - 2) := by
  have hconn := connected_mulCayley_largeDiamGenFinset (p := p) hn
  set s : Set (EberhardSabatiniGroup n p) :=
    (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))
  let s₀ : EberhardSabatiniGroup n p :=
    SemidirectProduct.inl (Multiplicative.ofAdd (stdDiffVec n p))
  let r : EberhardSabatiniGroup n p := SemidirectProduct.inr (finRotate n)
  have hs₀ : s₀ ∈ s :=
    Finset.mem_coe.mpr (mem_largeDiamGenFinset_iff.mpr (Or.inl rfl))
  have hr : r ∈ s :=
    Finset.mem_coe.mpr (mem_largeDiamGenFinset_iff.mpr
      (Or.inr ⟨finRotate n, mem_stdPermGenFinset_iff.mpr ⟨hn, Or.inr rfl⟩, rfl⟩))
  let a : Fin (n - 1) → ℤ :=
    fun k ↦ (∑ j : Fin (k.1 + 1), u.1 ⟨j.1, by omega⟩).valMinAbs
  have ha_cast :
      ∀ k : Fin (n - 1), (a k : ZMod p) = ∑ j : Fin (k.1 + 1), u.1 ⟨j.1, by omega⟩ :=
    fun k ↦ ZMod.coe_valMinAbs _
  have ha_le : ∀ k : Fin (n - 1), (a k).natAbs ≤ p / 2 :=
    fun k ↦ ZMod.natAbs_valMinAbs_le _
  let b : ℕ → ℤ := fun k ↦ if hk : k < n - 1 then a ⟨k, hk⟩ else 0
  have hb_le : ∀ k : ℕ, (b k).natAbs ≤ p / 2 := fun k ↦ by
    dsimp only [b]
    split_ifs with hk
    · exact ha_le ⟨k, hk⟩
    · simp
  let Q : ℕ → EberhardSabatiniGroup n p :=
    Nat.rec (s₀ ^ b 0) (fun j q ↦ q * r * s₀ ^ b (j + 1))
  have hQ_dist : ∀ j : ℕ,
      (SimpleGraph.mulCayley s).dist 1 (Q j) ≤ (j + 1) * (p / 2) + j := by
    intro j
    induction j with
    | zero =>
      simpa [Q] using (dist_mulCayley_one_zpow_le_of_mem hconn hs₀ (b 0)).trans (hb_le 0)
    | succ j ih =>
      have h1 := dist_mulCayley_one_mul_le hconn (Q j * r) (s₀ ^ b (j + 1))
      have h2 := dist_mulCayley_one_mul_le hconn (Q j) r
      have h3 := dist_mulCayley_one_le_one_of_mem hr
      have h4 := (dist_mulCayley_one_zpow_le_of_mem hconn hs₀ (b (j + 1))).trans (hb_le (j + 1))
      change (SimpleGraph.mulCayley s).dist 1 (Q j * r * s₀ ^ b (j + 1)) ≤ _
      calc
        (SimpleGraph.mulCayley s).dist 1 (Q j * r * s₀ ^ b (j + 1))
            ≤ ((SimpleGraph.mulCayley s).dist 1 (Q j) + 1) + (p / 2) := by omega
        _ ≤ (((j + 1) * (p / 2) + j) + 1) + (p / 2) := by omega
        _ = (j + 1 + 1) * (p / 2) + (j + 1) := by ring
  have hterm_eq : ∀ (k : ℕ) (hk : k < n - 1),
      SemidirectProduct.inl (Multiplicative.ofAdd (b k • adjDiffVec n p ⟨k, hk⟩)) =
        r ^ k * s₀ ^ b k * r⁻¹ ^ k := fun k hk ↦ by
    have hconj :
        SemidirectProduct.inl (Multiplicative.ofAdd (adjDiffVec n p ⟨k, hk⟩)) =
          r ^ k * s₀ * (r ^ k)⁻¹ := by
      have haut := SemidirectProduct.inl_aut (φ := deletedPermMulAction n p) (finRotate n ^ k)
        (Multiplicative.ofAdd (stdDiffVec n p))
      simpa [adjDiffVec, r, s₀, map_pow, map_inv] using haut
    rw [ofAdd_zsmul, map_zpow, hconj, conj_zpow, inv_pow]
  have hQ_prod : ∀ (j : ℕ) (hj : j + 1 ≤ n - 1),
      Q j * r⁻¹ ^ j =
        SemidirectProduct.inl
          (Multiplicative.ofAdd
            (∑ k : Fin (j + 1), b k.1 • adjDiffVec n p ⟨k.1, by omega⟩)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      simp only [Q, pow_zero, mul_one]
      rw [Fin.sum_univ_one]
      simpa using (hterm_eq 0 (by omega)).symm
    | succ j ih =>
      intro hj
      rw [Fin.sum_univ_castSucc, ofAdd_add, map_mul]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih (by omega), hterm_eq (j + 1) (by omega)]
      change (Q j * r * s₀ ^ b (j + 1)) * r⁻¹ ^ (j + 1) =
        (Q j * r⁻¹ ^ j) * (r ^ (j + 1) * s₀ ^ b (j + 1) * r⁻¹ ^ (j + 1))
      group
  have hlen : (n - 2) + 1 = n - 1 := by omega
  let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hlen
  have hu_eq :
      SemidirectProduct.inl (Multiplicative.ofAdd u) = Q (n - 2) * r⁻¹ ^ (n - 2) := by
    rw [hQ_prod (n - 2) (by omega)]
    congr 2
    rw [eq_sum_zsmul_adjDiffVec hn u a ha_cast, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hbk : b k.1 = a (e k) := dite_eq_left (by omega)
    have hk_eq : (⟨k.1, by omega⟩ : Fin (n - 1)) = e k := Fin.ext rfl
    rw [hbk, hk_eq]
  rw [hu_eq]
  have hr_inv_dist : (SimpleGraph.mulCayley s).dist 1 r⁻¹ ≤ 1 := by
    rw [dist_mulCayley_one_inv]; exact dist_mulCayley_one_le_one_of_mem hr
  have hrinv_pow := dist_mulCayley_one_pow_le hconn hr_inv_dist (n - 2)
  have htot := dist_mulCayley_one_mul_le hconn (Q (n - 2)) (r⁻¹ ^ (n - 2))
  have hQ_last := hQ_dist (n - 2)
  rw [hlen] at hQ_last
  omega

private lemma conj_swap_finRotate_pow {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : k + 1 < n) :
    (finRotate n ^ k) * Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * (finRotate n ^ k)⁻¹ =
      Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
  rw [Equiv.mul_swap_eq_swap_mul, mul_inv_cancel_right,
    finRotate_pow_apply_zero hn (by omega), finRotate_pow_apply_one hn hk]

private lemma dist_inr_adj_swap_le {n p : ℕ} [NeZero p] (hn : 2 ≤ n) {k : ℕ} (hk : k + 1 < n) :
    (SimpleGraph.mulCayley
      (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).dist 1
        (SemidirectProduct.inr (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)) ≤
      2 * (n - 1) := by
  have hconn := connected_mulCayley_largeDiamGenFinset (p := p) hn
  set s : Set (EberhardSabatiniGroup n p) :=
    (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))
  let t : EberhardSabatiniGroup n p :=
    SemidirectProduct.inr (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)
  let r : EberhardSabatiniGroup n p := SemidirectProduct.inr (finRotate n)
  have ht : t ∈ s :=
    Finset.mem_coe.mpr (mem_largeDiamGenFinset_iff.mpr
      (Or.inr ⟨_, mem_stdPermGenFinset_iff.mpr ⟨hn, Or.inl rfl⟩, rfl⟩))
  have hr : r ∈ s :=
    Finset.mem_coe.mpr (mem_largeDiamGenFinset_iff.mpr
      (Or.inr ⟨_, mem_stdPermGenFinset_iff.mpr ⟨hn, Or.inr rfl⟩, rfl⟩))
  have heq :
      (SemidirectProduct.inr (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) :
        EberhardSabatiniGroup n p) = r ^ k * t * r⁻¹ ^ k := by
    rw [← conj_swap_finRotate_pow hn hk]
    simp [r, t, map_mul, map_pow, map_inv, inv_pow]
  rw [heq]
  have h1 := dist_mulCayley_one_mul_le hconn (r ^ k * t) (r⁻¹ ^ k)
  have h2 := dist_mulCayley_one_mul_le hconn (r ^ k) t
  have h3 := dist_mulCayley_one_pow_le hconn (dist_mulCayley_one_le_one_of_mem hr) k
  have h4 := dist_mulCayley_one_le_one_of_mem ht
  have hr_inv : (SimpleGraph.mulCayley s).dist 1 r⁻¹ ≤ 1 := by
    rw [dist_mulCayley_one_inv]; exact dist_mulCayley_one_le_one_of_mem hr
  have h5 := dist_mulCayley_one_pow_le hconn hr_inv k
  omega

private lemma exists_perm_fix_step {n p : ℕ} [NeZero p] (hn : 2 ≤ n)
    {M : ℕ} (hM : M + 1 < n) :
    ∀ (d : ℕ) (σ : Equiv.Perm (Fin n)),
      (∀ i : Fin n, M + 1 < i.1 → σ i = i) →
      (M + 1) - (σ⁻¹ ⟨M + 1, hM⟩).1 = d →
      ∃ τ : Equiv.Perm (Fin n),
        (∀ i : Fin n, M < i.1 → τ i = i) ∧
        (SimpleGraph.mulCayley
          (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).dist 1
            (SemidirectProduct.inr σ) ≤
          (SimpleGraph.mulCayley
            (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).dist 1
              (SemidirectProduct.inr τ) + d * (2 * (n - 1)) := by
  intro d
  induction d with
  | zero =>
    intro σ hfix hd
    have hle : (σ⁻¹ ⟨M + 1, hM⟩).1 ≤ M + 1 := by
      by_contra hgt; push Not at hgt
      have h2 : M + 1 = (σ⁻¹ ⟨M + 1, hM⟩).1 := by
        have happly : σ (σ⁻¹ ⟨M + 1, hM⟩) = σ⁻¹ ⟨M + 1, hM⟩ := hfix (σ⁻¹ ⟨M + 1, hM⟩) hgt
        simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at happly
        exact congrArg Fin.val happly
      omega
    have hval : (σ⁻¹ ⟨M + 1, hM⟩).1 = M + 1 := by omega
    have hinv_eq : σ⁻¹ ⟨M + 1, hM⟩ = ⟨M + 1, hM⟩ := Fin.ext hval
    have hσM : σ ⟨M + 1, hM⟩ = ⟨M + 1, hM⟩ := by
      have h := congrArg (fun x ↦ σ x) hinv_eq
      simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h
      exact h.symm
    refine ⟨σ, fun i hi ↦ ?_, by simp⟩
    rcases eq_or_lt_of_le (show M + 1 ≤ i.1 by omega) with heq | hgt
    · have hiM : i = ⟨M + 1, hM⟩ := Fin.ext heq.symm
      rw [hiM, hσM]
    · exact hfix i hgt
  | succ d ih =>
    intro σ hfix hd
    let q : ℕ := (σ⁻¹ ⟨M + 1, hM⟩).1
    have hq_lt : q < M + 1 := by omega
    let sp : Equiv.Perm (Fin n) := Equiv.swap ⟨q, by omega⟩ ⟨q + 1, by omega⟩
    let σ' : Equiv.Perm (Fin n) := σ * sp
    have hfix' : ∀ i : Fin n, M + 1 < i.1 → σ' i = i := fun i hi ↦ by
      have hi1 : i ≠ ⟨q, by omega⟩ := fun h ↦ by have := Fin.mk.inj h.symm; omega
      have hi2 : i ≠ ⟨q + 1, by omega⟩ := fun h ↦ by have := Fin.mk.inj h.symm; omega
      simp [σ', sp, Equiv.swap_apply_of_ne_of_ne hi1 hi2, hfix i hi]
    have hσ'_apply : σ' ⟨q + 1, by omega⟩ = ⟨M + 1, hM⟩ := by
      have hq_fin : (⟨q, by omega⟩ : Fin n) = σ⁻¹ ⟨M + 1, hM⟩ := Fin.ext rfl
      simp [σ', sp, hq_fin]
    have hinv' : (σ'⁻¹ ⟨M + 1, hM⟩).1 = q + 1 := by
      have h : σ'⁻¹ (σ' ⟨q + 1, by omega⟩) = σ'⁻¹ ⟨M + 1, hM⟩ :=
        congrArg (fun x ↦ σ'⁻¹ x) hσ'_apply
      simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at h
      exact congrArg Fin.val h.symm
    obtain ⟨τ, hτ_fix, hτ_dist⟩ := ih σ' hfix' (by rw [hinv']; omega)
    refine ⟨τ, hτ_fix, ?_⟩
    have hσ_eq : σ = σ' * sp := by simp [σ', sp]
    have hconn := connected_mulCayley_largeDiamGenFinset (p := p) hn
    have hmul :
        (SimpleGraph.mulCayley
          (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).dist 1
            (SemidirectProduct.inr σ) ≤
          (SimpleGraph.mulCayley
            (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).dist 1
              (SemidirectProduct.inr σ') +
          (SimpleGraph.mulCayley
            (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).dist 1
              (SemidirectProduct.inr sp) := by
      rw [hσ_eq, map_mul]
      exact dist_mulCayley_one_mul_le hconn _ _
    have hsp := dist_inr_adj_swap_le (p := p) hn (k := q) (by omega)
    calc
      (SimpleGraph.mulCayley
          (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).dist 1
            (SemidirectProduct.inr σ)
          ≤ ((SimpleGraph.mulCayley
              (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).dist 1
                (SemidirectProduct.inr τ) + d * (2 * (n - 1))) + 2 * (n - 1) :=
            hmul.trans (Nat.add_le_add hτ_dist hsp)
      _ = (SimpleGraph.mulCayley
            (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).dist 1
              (SemidirectProduct.inr τ) + (d + 1) * (2 * (n - 1)) := by ring

private lemma dist_inr_perm_fix_le {n p : ℕ} [NeZero p] (hn : 2 ≤ n) :
    ∀ (M : ℕ), M < n → ∀ (σ : Equiv.Perm (Fin n)),
      (∀ i : Fin n, M < i.1 → σ i = i) →
      (SimpleGraph.mulCayley
        (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).dist 1
          (SemidirectProduct.inr σ) ≤
        M * (M + 1) * (n - 1) := by
  intro M
  induction M with
  | zero =>
    intro _ σ hfix
    have hσ1 : σ = 1 := by
      refine Equiv.ext fun i ↦ ?_
      simp only [Equiv.Perm.coe_one, id_eq]
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq]
        by_contra hne
        have hpos : 0 < (σ ⟨0, by omega⟩).1 := by
          by_contra hz
          exact hne (Fin.ext (by omega : (σ ⟨0, by omega⟩).1 = 0))
        exact hne (σ.injective (hfix (σ ⟨0, by omega⟩) hpos))
      · exact hfix i (by omega)
    simp [hσ1]
  | succ M ih =>
    intro hM σ hfix
    let d : ℕ := (M + 1) - (σ⁻¹ ⟨M + 1, hM⟩).1
    have hd_le : d ≤ M + 1 := Nat.sub_le _ _
    obtain ⟨τ, hτ_fix, hτ_dist⟩ := exists_perm_fix_step (p := p) hn hM d σ hfix rfl
    have hτ_le := ih (by omega) τ hτ_fix
    have hd_mul : d * (2 * (n - 1)) ≤ (M + 1) * (2 * (n - 1)) :=
      Nat.mul_le_mul_right _ hd_le
    calc
      (SimpleGraph.mulCayley
          (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).dist 1
            (SemidirectProduct.inr σ)
          ≤ M * (M + 1) * (n - 1) + (M + 1) * (2 * (n - 1)) :=
            hτ_dist.trans (Nat.add_le_add hτ_le hd_mul)
      _ = (M + 1) * (M + 2) * (n - 1) := by ring

private lemma dist_inr_largeDiamGenFinset_le {n p : ℕ} [NeZero p] (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    (SimpleGraph.mulCayley
      (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).dist 1
        (SemidirectProduct.inr σ) ≤
      n ^ 3 := by
  have h1 := dist_inr_perm_fix_le (p := p) hn (n - 1) (by omega) σ (fun i hi ↦ by omega)
  have hlen : n - 1 + 1 = n := by omega
  rw [hlen] at h1
  have hle : (n - 1) * n * (n - 1) ≤ n * n * n :=
    Nat.mul_le_mul (Nat.mul_le_mul_right n (Nat.sub_le n 1)) (Nat.sub_le n 1)
  exact h1.trans (hle.trans_eq (by ring))

/-- Explicit word-length upper bound on the Cayley distance of `EberhardSabatiniGroup n p` with
respect to `largeDiamGenFinset n p`: for all `2 ≤ n`, `p ≠ 0`, and `g₁, g₂`,
`dist g₁ g₂ ≤ (n - 1) * (p / 2) + 2 * n + n ^ 3`. -/
theorem dist_mulCayley_largeDiamGenFinset_le {n p : ℕ} [NeZero p] (hn : 2 ≤ n)
    (g₁ g₂ : EberhardSabatiniGroup n p) :
    (SimpleGraph.mulCayley
      (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).dist g₁ g₂ ≤
      (n - 1) * (p / 2) + 2 * n + n ^ 3 := by
  rw [dist_mulCayley_eq_dist_one]
  set g : EberhardSabatiniGroup n p := g₁⁻¹ * g₂
  have hg_eq :
      g = SemidirectProduct.inl (Multiplicative.ofAdd (Multiplicative.toAdd g.left)) *
        SemidirectProduct.inr g.right := by
    simp
  rw [hg_eq]
  have hconn := connected_mulCayley_largeDiamGenFinset (p := p) hn
  have hmul := dist_mulCayley_one_mul_le hconn
    (SemidirectProduct.inl (Multiplicative.ofAdd (Multiplicative.toAdd g.left)))
    (SemidirectProduct.inr g.right)
  have hl := dist_inl_largeDiamGenFinset_le hn (Multiplicative.toAdd g.left)
  have hr := dist_inr_largeDiamGenFinset_le (p := p) hn g.right
  omega

/-- Diameter upper bound on `Cay(G_{n, p}, Y)`: for all `2 ≤ n` and `p ≠ 0`,
`diam(Cay(G_{n, p}, Y)) ≤ (n - 1) ⌊p / 2⌋ + 2n + n³`. -/
theorem diam_largeDiamGenFinset_le {n p : ℕ} [NeZero p] (hn : 2 ≤ n) :
    (cayleyMultigraph (EberhardSabatiniGroup n p)
      (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).diam ≤
      (n - 1) * (p / 2) + 2 * n + n ^ 3 :=
  Group.diam_cayleyMultigraph_le_iff_mulCayley.mpr (dist_mulCayley_largeDiamGenFinset_le hn)

private lemma perm_fin_two_eq_one_or_swap (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  revert σ; decide

/-- Sharp `n = 2` Cayley distance upper bound: for `p ≠ 0`, every pair of elements in
`EberhardSabatiniGroup 2 p` is at Cayley distance at most `p / 2 + 1` with respect to
`largeDiamGenFinset 2 p`. -/
theorem dist_mulCayley_largeDiamGenFinset_two_le {p : ℕ} [NeZero p]
    (g₁ g₂ : EberhardSabatiniGroup 2 p) :
    (SimpleGraph.mulCayley
      (largeDiamGenFinset 2 p : Set (EberhardSabatiniGroup 2 p))).dist g₁ g₂ ≤
      p / 2 + 1 := by
  rw [dist_mulCayley_eq_dist_one]
  set g : EberhardSabatiniGroup 2 p := g₁⁻¹ * g₂
  have hg_eq :
      g = SemidirectProduct.inl (Multiplicative.ofAdd (Multiplicative.toAdd g.left)) *
        SemidirectProduct.inr g.right := by
    simp
  rw [hg_eq]
  have hconn := connected_mulCayley_largeDiamGenFinset (p := p) (le_refl 2)
  have hmul := dist_mulCayley_one_mul_le hconn
    (SemidirectProduct.inl (Multiplicative.ofAdd (Multiplicative.toAdd g.left)))
    (SemidirectProduct.inr g.right)
  have hl := dist_inl_largeDiamGenFinset_le (p := p) (le_refl 2) (Multiplicative.toAdd g.left)
  have hr :
      (SimpleGraph.mulCayley
        (largeDiamGenFinset 2 p : Set (EberhardSabatiniGroup 2 p))).dist 1
          (SemidirectProduct.inr g.right) ≤ 1 := by
    rcases perm_fin_two_eq_one_or_swap g.right with h1 | hswap
    · simp [h1]
    · rw [hswap]
      exact dist_mulCayley_one_le_one_of_mem
        (Finset.mem_coe.mpr (mem_largeDiamGenFinset_iff.mpr
          (Or.inr ⟨_, mem_stdPermGenFinset_iff.mpr ⟨le_refl 2, Or.inl rfl⟩, rfl⟩)))
  omega

/-- Large-prime counterexample to the intermediate display `⌊pn / 2⌋`: for every `2 ≤ n` and every
prime `p > 4 * n + 2 * n ^ 3 + 2`, all pairs in `EberhardSabatiniGroup n p` satisfy
`dist g₁ g₂ < (p * n) / 2`. -/
theorem dist_mulCayley_largeDiamGenFinset_lt_half_mul {n p : ℕ} (hn : 2 ≤ n)
    (hp : p.Prime) (hp_large : 4 * n + 2 * n ^ 3 + 2 < p)
    (g₁ g₂ : EberhardSabatiniGroup n p) :
    (SimpleGraph.mulCayley
      (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).dist g₁ g₂ <
      (p * n) / 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hdist := dist_mulCayley_largeDiamGenFinset_le hn g₁ g₂
  have hq_gt : 2 * n + n ^ 3 < p / 2 := by omega
  have hmul_le : n * (p / 2) ≤ (p * n) / 2 := by
    have hp_div : 2 * (p / 2) ≤ p := Nat.mul_div_le p 2
    have hpn : 2 * (n * (p / 2)) ≤ p * n := by nlinarith
    omega
  have hsplit : n * (p / 2) = (n - 1) * (p / 2) + p / 2 := by
    have h1 : n - 1 + 1 = n := by omega
    calc
      n * (p / 2) = (n - 1 + 1) * (p / 2) := by rw [h1]
      _ = (n - 1) * (p / 2) + p / 2 := by ring
  omega

/-- Large-prime diameter counterexample to the intermediate display `⌊pn / 2⌋`: for every `2 ≤ n`
and `p > 4 * n + 2 * n ^ 3 + 2` (`p ≠ 0`),
`diam(Cay(G_{n, p}, Y)) < (p * n) / 2`. -/
theorem diam_largeDiamGenFinset_lt_half_mul_of_gt {n p : ℕ} [NeZero p] (hn : 2 ≤ n)
    (hp_large : 4 * n + 2 * n ^ 3 + 2 < p) :
    (cayleyMultigraph (EberhardSabatiniGroup n p)
      (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).diam <
      (p * n) / 2 := by
  have hdiam := diam_largeDiamGenFinset_le (p := p) hn
  have hq_gt : 2 * n + n ^ 3 < p / 2 := by omega
  have hmul_le : n * (p / 2) ≤ (p * n) / 2 := by
    have hp_div : 2 * (p / 2) ≤ p := Nat.mul_div_le p 2
    have hpn : 2 * (n * (p / 2)) ≤ p * n := by nlinarith
    omega
  have hsplit : n * (p / 2) = (n - 1) * (p / 2) + p / 2 := by
    have h1 : n - 1 + 1 = n := by omega
    calc
      n * (p / 2) = (n - 1 + 1) * (p / 2) := by rw [h1]
      _ = (n - 1) * (p / 2) + p / 2 := by ring
  omega

/-- Concrete small-parameter counterexample at `n = 2, p = 5`: every pair of elements in
`EberhardSabatiniGroup 2 5` has Cayley distance strictly less than `(5 * 2) / 2 = 5`. -/
theorem dist_mulCayley_largeDiamGenFinset_two_five_lt
    (g₁ g₂ : EberhardSabatiniGroup 2 5) :
    (SimpleGraph.mulCayley
      (largeDiamGenFinset 2 5 : Set (EberhardSabatiniGroup 2 5))).dist g₁ g₂ <
      (5 * 2) / 2 :=
  (dist_mulCayley_largeDiamGenFinset_two_le g₁ g₂).trans_lt (by omega)

/-- Concrete small-parameter diameter counterexample at `n = 2, p = 5`:
`diam(Cay(G_{2, 5}, Y)) < (5 * 2) / 2 = 5`. -/
theorem diam_largeDiamGenFinset_two_five_lt :
    (cayleyMultigraph (EberhardSabatiniGroup 2 5)
      (largeDiamGenFinset 2 5 : Set (EberhardSabatiniGroup 2 5))).diam <
      (5 * 2) / 2 := by
  have hle :
      (cayleyMultigraph (EberhardSabatiniGroup 2 5)
        (largeDiamGenFinset 2 5 : Set (EberhardSabatiniGroup 2 5))).diam ≤ 4 :=
    Group.diam_cayleyMultigraph_le_iff_mulCayley.mpr fun g₁ g₂ ↦
      Nat.le_of_lt_succ (dist_mulCayley_largeDiamGenFinset_two_five_lt g₁ g₂)
  exact hle.trans_lt (by decide)

/-- Refutation of the universal lower-bound claim `(p * n) / 2 ≤ diam(Cay(G_{n, p}, Y))` for
all `2 ≤ n` and prime `p`, witnessed by `n = 2, p = 5`. -/
theorem not_diam_largeDiamGenFinset_ge_half_mul :
    ¬ ∀ (n p : ℕ) [NeZero p], 2 ≤ n → Nat.Prime p →
      (p * n) / 2 ≤
        (cayleyMultigraph (EberhardSabatiniGroup n p)
          (largeDiamGenFinset n p : Set (EberhardSabatiniGroup n p))).diam := by
  intro h
  have hge := h 2 5 (by decide) (by decide)
  exact absurd diam_largeDiamGenFinset_two_five_lt (Nat.not_lt_of_ge hge)

end

end Papers.arxiv_2602_13582
