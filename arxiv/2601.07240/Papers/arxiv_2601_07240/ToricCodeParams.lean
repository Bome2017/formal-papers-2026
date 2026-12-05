module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, "Bias-Aware BP Decoding
   of Quantum Codes via Directional Degeneracy", arXiv:2601.07240 (v1),
   https://arxiv.org/abs/2601.07240. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07240.OrientationCodes

/-!
# Quantum Code Parameters of the Periodic Toric Code

This module proves the exact quantum CSS code parameters `⟦2L², 2, L⟧` for `toricCSSCode L` for
every lattice size `L ≥ 1`, together with the `L = 9` specialization `⟦162, 2, 9⟧` stated in
Section 6.1 of Mohammad Rowshan, *Bias-Aware BP Decoding of Quantum Codes via Directional
Degeneracy* (`arXiv:2601.07240v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_07240.rank_toricCheckX`, `Papers.arxiv_2601_07240.rank_toricCheckZ`:
  exact `GF(2)` ranks `L^2 - 1` of the star and plaquette parity-check matrices for every `L ≥ 1`.
* `Papers.arxiv_2601_07240.logicalDim_toricCSSCode`:
  exact logical qubit count `k = 2` for every `L ≥ 1`.
* `Papers.arxiv_2601_07240.toricLogicalX`, `Papers.arxiv_2601_07240.toricLogicalZ`,
  `Papers.arxiv_2601_07240.minDistance_toricCSSCode`,
  `Papers.arxiv_2601_07240.toricCSSCode_nine_params`:
  canonical weight-`L` logical operators, exact quantum minimum distance `d = L` for all `L ≥ 1`,
  and the `⟦162, 2, 9⟧` parameters at `L = 9`.

## Source correspondence

Compiled source: `Anisotropic_Decoding_qLDPC_short.tex`
(`arXiv:2601.07240v1`), Section 6.1 (, line 752).
-/

public section

namespace Papers.arxiv_2601_07240

open Finset Matrix

/-! ### 1. Lattice constancy and periodic prefix-sum identities -/

private lemma zmod2_add_eq_zero_iff (x y : ZMod 2) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc x = x + (y + y) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = (x + y) + y := (add_assoc x y y).symm
      _ = y := by rw [h, zero_add]
  · rintro rfl
    exact CharTwo.add_self_eq_zero x

private lemma fin_ofNat_val_self {L : ℕ} [NeZero L] (x : Fin L) : Fin.ofNat L x.1 = x := by
  ext
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt x.2]

private lemma fin_ofNat_succ {L : ℕ} [NeZero L] (n : ℕ) :
    Fin.ofNat L (n + 1) = Fin.ofNat L n + 1 := by
  ext
  simp [Fin.val_add, Nat.add_mod]

private lemma eq_const_1d_of_add_one_eq {L : ℕ} [NeZero L] (f : Fin L → ZMod 2)
    (hf : ∀ x : Fin L, f (x + 1) = f x) (x : Fin L) :
    f x = f 0 := by
  have hnat : ∀ n : ℕ, f (Fin.ofNat L n) = f 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [fin_ofNat_succ, hf, ih]
  simpa only [fin_ofNat_val_self] using hnat x.1

private lemma eq_const_2d_of_add_one_eq {L : ℕ} [NeZero L] (f : Fin L × Fin L → ZMod 2)
    (hx : ∀ x y : Fin L, f (x + 1, y) = f (x, y))
    (hy : ∀ x y : Fin L, f (x, y + 1) = f (x, y))
    (p : Fin L × Fin L) :
    f p = f (0, 0) :=
  (eq_const_1d_of_add_one_eq (fun u ↦ f (u, p.2)) (fun u ↦ hx u p.2) p.1).trans
    (eq_const_1d_of_add_one_eq (fun v ↦ f (0, v)) (fun v ↦ hy 0 v) p.2)

private lemma fin_ofNat_sub_one {L : ℕ} [NeZero L] :
    Fin.ofNat L (L - 1) = (0 : Fin L) - 1 := by
  have hL : 0 < L := NeZero.pos L
  apply eq_sub_of_add_eq
  rw [← fin_ofNat_succ, Nat.sub_add_cancel hL]
  ext
  simp

private lemma prefixSum_add_succ {L : ℕ} [NeZero L] (g : Fin L → ZMod 2)
    (hsum : ∑ z : Fin L, g z = 0) (z : Fin L) :
    (∑ j ∈ Finset.range (z + 1).1, g (Fin.ofNat L j)) +
      (∑ j ∈ Finset.range z.1, g (Fin.ofNat L j)) = g z := by
  have hL : 0 < L := NeZero.pos L
  by_cases hlt : z.1 + 1 < L
  · have hval : (z + 1).1 = z.1 + 1 := by
      have h1 : (1 : Fin L).1 = 1 := Nat.mod_eq_of_lt (by omega : 1 < L)
      rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt]
    rw [hval, Finset.sum_range_succ, fin_ofNat_val_self]
    calc (∑ j ∈ Finset.range z.1, g (Fin.ofNat L j)) + g z +
          (∑ j ∈ Finset.range z.1, g (Fin.ofNat L j))
        = ((∑ j ∈ Finset.range z.1, g (Fin.ofNat L j)) +
            (∑ j ∈ Finset.range z.1, g (Fin.ofNat L j))) + g z := by ring
      _ = g z := by rw [CharTwo.add_self_eq_zero, zero_add]
  · have hz1 : z.1 + 1 = L := by omega
    have hz_eq : z = Fin.ofNat L (L - 1) := by
      ext
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have hsucc_eq : z + 1 = 0 := by rw [hz_eq, fin_ofNat_sub_one, sub_add_cancel]
    have hfull : (∑ j ∈ Finset.range (L - 1), g (Fin.ofNat L j)) + g z = 0 := by
      have huniv : (∑ w : Fin L, g w) = ∑ j ∈ Finset.range L, g (Fin.ofNat L j) :=
        Finset.sum_bij (fun w _ ↦ w.1) (fun w _ ↦ Finset.mem_range.mpr w.2)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩,
            Finset.mem_univ _, rfl⟩) (fun w _ ↦ by rw [fin_ofNat_val_self])
      have hsplit := Finset.sum_range_succ (fun j : ℕ ↦ g (Fin.ofNat L j)) (L - 1)
      rw [Nat.sub_add_cancel hL, ← huniv, hsum, ← hz_eq] at hsplit
      exact hsplit.symm
    have hpred : ∑ j ∈ Finset.range z.1, g (Fin.ofNat L j) = g z := by
      rw [show z.1 = L - 1 by omega]
      exact (zmod2_add_eq_zero_iff _ _).mp hfull
    rw [hsucc_eq, Fin.val_zero, Finset.range_zero, Finset.sum_empty, zero_add, hpred]

/-! ### 2. Parity-check evaluations, matrix ranks, and logical dimension -/

private lemma sum_toricIdx {L : ℕ} [NeZero L] {M : Type*} [AddCommMonoid M]
    (f : Fin (2 * L * L) → M) :
    (∑ i : Fin (2 * L * L), f i) =
      (∑ p : Fin L × Fin L, f (toricHorizIdx L p.1 p.2)) +
      (∑ p : Fin L × Fin L, f (toricVertIdx L p.1 p.2)) := by
  rw [← Equiv.sum_comp (toricIdxEquiv L), Fintype.sum_sum_type]
  rfl

private lemma sum_prod_ite_mul_pair {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (a₀ : α) (b₀ : β) (f : α × β → ZMod 2) :
    (∑ u : α, ∑ w : β, f (u, w) * (if a₀ = u ∧ b₀ = w then 1 else 0)) = f (a₀, b₀) := by
  have h1 : ∀ u : α, (∑ w : β, f (u, w) * (if a₀ = u ∧ b₀ = w then 1 else 0)) =
      if u = a₀ then f (u, b₀) else 0 := by
    intro u
    by_cases hu : u = a₀
    · subst hu
      have hiff : ∀ w : β, (b₀ = w) ↔ (w = b₀) := fun _ ↦ eq_comm
      simp [hiff]
    · simp [hu, Ne.symm hu]
  simp_rw [h1]
  simp

private lemma sum_prod_ite_val {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (a₀ : α) (b₀ : β) (f : α × β → ZMod 2) :
    (∑ p : α × β, if p.1 = a₀ ∧ p.2 = b₀ then f p else 0) = f (a₀, b₀) := by
  have hiff : ∀ p : α × β, (p.1 = a₀ ∧ p.2 = b₀) ↔ p = (a₀, b₀) :=
    fun p ↦ ⟨fun h ↦ Prod.ext h.1 h.2, fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
  simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma vecMul_toric_edge {L : ℕ}
    (M : Matrix (Fin L × Fin L) (Fin (2 * L * L)) (ZMod 2)) (i : Fin (2 * L * L))
    (p₁ p₂ : Fin L × Fin L)
    (hM : ∀ u w : Fin L, M (u, w) i =
      (if p₁.1 = u ∧ p₁.2 = w then 1 else 0) + (if p₂.1 = u ∧ p₂.2 = w then 1 else 0))
    (a : Fin L × Fin L → ZMod 2) :
    (a ᵥ* M) i = a p₁ + a p₂ := by
  rw [Matrix.vecMul_apply, dotProduct, Fintype.sum_prod_type]
  simp_rw [Matrix.col_apply, hM, mul_add, Finset.sum_add_distrib]
  rw [sum_prod_ite_mul_pair p₁.1 p₁.2 a, sum_prod_ite_mul_pair p₂.1 p₂.2 a]

private lemma vecMul_toricCheckX_horiz {L : ℕ} [NeZero L]
    (v : Fin L × Fin L → ZMod 2) (x y : Fin L) :
    (v ᵥ* toricCheckX L) (toricHorizIdx L x y) = v (x, y) + v (x + 1, y) := by
  refine vecMul_toric_edge (toricCheckX L) (toricHorizIdx L x y) (x, y) (x + 1, y) (fun u w ↦ ?_) v
  have h : (x = u - 1) ↔ (x + 1 = u) := by rw [eq_comm, sub_eq_iff_eq_add, eq_comm]
  simp only [toricCheckX_toricHorizIdx, h]

private lemma vecMul_toricCheckX_vert {L : ℕ} [NeZero L]
    (v : Fin L × Fin L → ZMod 2) (x y : Fin L) :
    (v ᵥ* toricCheckX L) (toricVertIdx L x y) = v (x, y) + v (x, y + 1) := by
  refine vecMul_toric_edge (toricCheckX L) (toricVertIdx L x y) (x, y) (x, y + 1) (fun u w ↦ ?_) v
  have h : (y = w - 1) ↔ (y + 1 = w) := by rw [eq_comm, sub_eq_iff_eq_add, eq_comm]
  simp only [toricCheckX_toricVertIdx, h]

private lemma vecMul_toricCheckZ_horiz {L : ℕ} [NeZero L]
    (a : Fin L × Fin L → ZMod 2) (x y : Fin L) :
    (a ᵥ* toricCheckZ L) (toricHorizIdx L x y) = a (x, y) + a (x, y - 1) := by
  refine vecMul_toric_edge (toricCheckZ L) (toricHorizIdx L x y) (x, y) (x, y - 1) (fun p q ↦ ?_) a
  simp only [toricCheckZ_toricHorizIdx, ← sub_eq_iff_eq_add]

private lemma vecMul_toricCheckZ_vert {L : ℕ} [NeZero L]
    (a : Fin L × Fin L → ZMod 2) (x y : Fin L) :
    (a ᵥ* toricCheckZ L) (toricVertIdx L x y) = a (x, y) + a (x - 1, y) := by
  refine vecMul_toric_edge (toricCheckZ L) (toricVertIdx L x y) (x, y) (x - 1, y) (fun p q ↦ ?_) a
  simp only [toricCheckZ_toricVertIdx, ← sub_eq_iff_eq_add]

private lemma mulVec_toricCheckX_apply {L : ℕ} [NeZero L]
    (v : Fin (2 * L * L) → ZMod 2) (u w : Fin L) :
    (toricCheckX L *ᵥ v) (u, w) =
      v (toricHorizIdx L u w) + v (toricHorizIdx L (u - 1) w) +
      v (toricVertIdx L u w) + v (toricVertIdx L u (w - 1)) := by
  rw [Matrix.mulVec_apply, dotProduct, sum_toricIdx]
  simp only [Matrix.row_apply, toricCheckX_toricHorizIdx, toricCheckX_toricVertIdx, add_mul,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, sum_prod_ite_val]
  ring

private lemma mulVec_toricCheckZ_apply {L : ℕ} [NeZero L]
    (v : Fin (2 * L * L) → ZMod 2) (p q : Fin L) :
    (toricCheckZ L *ᵥ v) (p, q) =
      v (toricHorizIdx L p q) + v (toricHorizIdx L p (q + 1)) +
      v (toricVertIdx L p q) + v (toricVertIdx L (p + 1) q) := by
  rw [Matrix.mulVec_apply, dotProduct, sum_toricIdx]
  simp only [Matrix.row_apply, toricCheckZ_toricHorizIdx, toricCheckZ_toricVertIdx, add_mul,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, sum_prod_ite_val]
  ring

private lemma rank_eq_sq_sub_one_of_ker_transpose_const {L : ℕ} [NeZero L]
    (M : Matrix (Fin L × Fin L) (Fin (2 * L * L)) (ZMod 2))
    (hker : ∀ v : Fin L × Fin L → ZMod 2, v ᵥ* M = 0 ↔ ∀ p, v p = v (0, 0)) :
    M.rank = L * L - 1 := by
  let ones : Fin L × Fin L → ZMod 2 := fun _ ↦ 1
  have hker_eq : LinearMap.ker Mᵀ.mulVecLin = Submodule.span (ZMod 2) {ones} := by
    ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose, hker v,
      Submodule.mem_span_singleton]
    exact ⟨fun hv ↦ ⟨v (0, 0), funext fun p ↦ by simp [ones, hv p]⟩,
      fun ⟨c, hc⟩ p ↦ by simp [← hc, ones]⟩
  have hones_ne : ones ≠ 0 := fun h ↦ by simpa [ones] using congrFun h (0, 0)
  have hfin_ker : Module.finrank (ZMod 2) (LinearMap.ker Mᵀ.mulVecLin) = 1 := by
    rw [hker_eq, finrank_span_singleton hones_ne]
  have hrk_null := Mᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, hfin_ker] at hrk_null
  rw [← Matrix.rank_transpose, Matrix.rank]
  omega

/-- The `X`-check matrix `toricCheckX L` of the `L × L` periodic toric code has `GF(2)` rank
`L^2 - 1` for every `L ≥ 1`. -/
theorem rank_toricCheckX (L : ℕ) [NeZero L] :
    (toricCheckX L).rank = L * L - 1 := by
  refine rank_eq_sq_sub_one_of_ker_transpose_const (toricCheckX L) fun v ↦ ⟨fun hv ↦
    eq_const_2d_of_add_one_eq v
      (fun x y ↦ ((zmod2_add_eq_zero_iff _ _).mp
        (by simpa [vecMul_toricCheckX_horiz] using congrFun hv (toricHorizIdx L x y))).symm)
      (fun x y ↦ ((zmod2_add_eq_zero_iff _ _).mp
        (by simpa [vecMul_toricCheckX_vert] using congrFun hv (toricVertIdx L x y))).symm),
    fun hv ↦ funext fun i ↦ by
      rcases toricIdx_cases L i with ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩
      · simp [vecMul_toricCheckX_horiz, hv (x, y), hv (x + 1, y), CharTwo.add_self_eq_zero]
      · simp [vecMul_toricCheckX_vert, hv (x, y), hv (x, y + 1), CharTwo.add_self_eq_zero]⟩

/-- The `Z`-check matrix `toricCheckZ L` of the `L × L` periodic toric code has `GF(2)` rank
`L^2 - 1` for every `L ≥ 1`. -/
theorem rank_toricCheckZ (L : ℕ) [NeZero L] :
    (toricCheckZ L).rank = L * L - 1 := by
  refine rank_eq_sq_sub_one_of_ker_transpose_const (toricCheckZ L) fun a ↦ ⟨fun ha ↦
    eq_const_2d_of_add_one_eq a
      (fun x y ↦ (zmod2_add_eq_zero_iff _ _).mp (by
        simpa [vecMul_toricCheckZ_vert] using congrFun ha (toricVertIdx L (x + 1) y)))
      (fun x y ↦ (zmod2_add_eq_zero_iff _ _).mp (by
        simpa [vecMul_toricCheckZ_horiz] using congrFun ha (toricHorizIdx L x (y + 1)))),
    fun ha ↦ funext fun i ↦ by
      rcases toricIdx_cases L i with ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩
      · simp [vecMul_toricCheckZ_horiz, ha (x, y), ha (x, y - 1), CharTwo.add_self_eq_zero]
      · simp [vecMul_toricCheckZ_vert, ha (x, y), ha (x - 1, y), CharTwo.add_self_eq_zero]⟩

/-- The periodic `L × L` toric code encodes `2` logical qubits for every `L ≥ 1`. -/
theorem logicalDim_toricCSSCode (L : ℕ) [NeZero L] :
    (toricCSSCode L).logicalDim = 2 := by
  rw [InformationTheory.CSSCode.logicalDim_eq_card_sub_rank, Fintype.card_fin]
  change 2 * L * L - (toricCheckX L).rank - (toricCheckZ L).rank = 2
  rw [rank_toricCheckX, rank_toricCheckZ]
  have hsq : 0 < L * L := Nat.mul_pos (NeZero.pos L) (NeZero.pos L)
  have h2 : 2 * L * L = L * L + L * L := by ring
  omega

/-! ### 3. Logical operators and quantum minimum distance -/

/-- Canonical weight-`L` nontrivial `X`-logical operator supported along `toricHorizIdx L 0 y`. -/
@[expose] def toricLogicalX (L : ℕ) [NeZero L] : Fin (2 * L * L) → ZMod 2 :=
  fun i ↦ if ∃ y : Fin L, i = toricHorizIdx L 0 y then 1 else 0

/-- Definitional unfolding of `toricLogicalX`. -/
theorem toricLogicalX_def (L : ℕ) [NeZero L] :
    toricLogicalX L =
      fun i ↦ if ∃ y : Fin L, i = toricHorizIdx L 0 y then (1 : ZMod 2) else 0 := rfl

/-- Evaluation of `toricLogicalX L` on horizontal edges. -/
@[simp]
theorem toricLogicalX_toricHorizIdx (L : ℕ) [NeZero L] (x y : Fin L) :
    toricLogicalX L (toricHorizIdx L x y) = if x = 0 then 1 else 0 := by
  have hex : (∃ y' : Fin L, toricHorizIdx L x y = toricHorizIdx L 0 y') ↔ x = 0 :=
    ⟨fun ⟨_, hy'⟩ ↦ (Prod.mk.inj (toricHorizIdx_injective L hy')).1, fun hx ↦ ⟨y, hx ▸ rfl⟩⟩
  simp only [toricLogicalX, hex]

/-- Evaluation of `toricLogicalX L` on vertical edges. -/
@[simp]
theorem toricLogicalX_toricVertIdx (L : ℕ) [NeZero L] (x y : Fin L) :
    toricLogicalX L (toricVertIdx L x y) = 0 := by
  have hnot : ¬ ∃ y' : Fin L, toricVertIdx L x y = toricHorizIdx L 0 y' :=
    fun ⟨y', hy'⟩ ↦ toricHorizIdx_ne_toricVertIdx L 0 y' x y hy'.symm
  simp only [toricLogicalX, hnot, ↓reduceIte]

/-- Canonical weight-`L` nontrivial `Z`-logical operator supported along `toricHorizIdx L x 0`. -/
@[expose] def toricLogicalZ (L : ℕ) [NeZero L] : Fin (2 * L * L) → ZMod 2 :=
  fun i ↦ if ∃ x : Fin L, i = toricHorizIdx L x 0 then 1 else 0

/-- Definitional unfolding of `toricLogicalZ`. -/
theorem toricLogicalZ_def (L : ℕ) [NeZero L] :
    toricLogicalZ L =
      fun i ↦ if ∃ x : Fin L, i = toricHorizIdx L x 0 then (1 : ZMod 2) else 0 := rfl

/-- Evaluation of `toricLogicalZ L` on horizontal edges. -/
@[simp]
theorem toricLogicalZ_toricHorizIdx (L : ℕ) [NeZero L] (x y : Fin L) :
    toricLogicalZ L (toricHorizIdx L x y) = if y = 0 then 1 else 0 := by
  have hex : (∃ x' : Fin L, toricHorizIdx L x y = toricHorizIdx L x' 0) ↔ y = 0 :=
    ⟨fun ⟨_, hx'⟩ ↦ (Prod.mk.inj (toricHorizIdx_injective L hx')).2, fun hy ↦ ⟨x, hy ▸ rfl⟩⟩
  simp only [toricLogicalZ, hex]

/-- Evaluation of `toricLogicalZ L` on vertical edges. -/
@[simp]
theorem toricLogicalZ_toricVertIdx (L : ℕ) [NeZero L] (x y : Fin L) :
    toricLogicalZ L (toricVertIdx L x y) = 0 := by
  have hnot : ¬ ∃ x' : Fin L, toricVertIdx L x y = toricHorizIdx L x' 0 :=
    fun ⟨x', hx'⟩ ↦ toricHorizIdx_ne_toricVertIdx L x' 0 x y hx'.symm
  simp only [toricLogicalZ, hnot, ↓reduceIte]

private lemma toricLogicalX_mem_zCode (L : ℕ) [NeZero L] :
    toricLogicalX L ∈ (toricCSSCode L).zCode := by
  rw [InformationTheory.CSSCode.mem_zCode_iff]
  change toricCheckZ L *ᵥ toricLogicalX L = 0
  ext ⟨p, q⟩
  simp [mulVec_toricCheckZ_apply, CharTwo.add_self_eq_zero]

private lemma toricLogicalZ_mem_xCode (L : ℕ) [NeZero L] :
    toricLogicalZ L ∈ (toricCSSCode L).xCode := by
  rw [InformationTheory.CSSCode.mem_xCode_iff]
  change toricCheckX L *ᵥ toricLogicalZ L = 0
  ext ⟨u, v⟩
  simp [mulVec_toricCheckX_apply, CharTwo.add_self_eq_zero]

private lemma dotProduct_toricLogicalZ_toricLogicalX (L : ℕ) [NeZero L] :
    dotProduct (toricLogicalZ L) (toricLogicalX L) = 1 := by
  rw [dotProduct, sum_toricIdx]
  have hh : (∑ p : Fin L × Fin L,
      toricLogicalZ L (toricHorizIdx L p.1 p.2) *
      toricLogicalX L (toricHorizIdx L p.1 p.2)) = 1 := by
    simp only [toricLogicalZ_toricHorizIdx, toricLogicalX_toricHorizIdx]
    have hterm : ∀ p : Fin L × Fin L,
        (if p.2 = 0 then (1 : ZMod 2) else 0) * (if p.1 = 0 then 1 else 0) =
        if p = (0, 0) then 1 else 0 := fun ⟨x, y⟩ ↦ by
      by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hh]
  simp

private lemma toricLogicalX_notMem_xStabilizer (L : ℕ) [NeZero L] :
    toricLogicalX L ∉ (toricCSSCode L).xStabilizer := by
  rw [InformationTheory.CSSCode.mem_xStabilizer_iff]
  rintro ⟨a, ha⟩
  have hz := toricLogicalZ_mem_xCode L
  rw [InformationTheory.CSSCode.mem_xCode_iff] at hz
  change toricCheckX L *ᵥ toricLogicalZ L = 0 at hz
  have h1 : dotProduct (toricLogicalZ L) (a ᵥ* toricCheckX L) = 1 := by
    rw [show a ᵥ* toricCheckX L = toricLogicalX L from ha]
    exact dotProduct_toricLogicalZ_toricLogicalX L
  have h0 : dotProduct (toricLogicalZ L) (a ᵥ* toricCheckX L) = 0 := by
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, hz, dotProduct_zero]
  exact one_ne_zero (h1.symm.trans h0)

private lemma hammingNorm_toricLogicalX (L : ℕ) [NeZero L] :
    hammingNorm (toricLogicalX L) = L := by
  classical
  have hsupp : (Finset.univ.filter fun i : Fin (2 * L * L) ↦ toricLogicalX L i ≠ 0) =
      (Finset.univ : Finset (Fin L)).image (fun y ↦ toricHorizIdx L 0 y) := by
    ext i
    simp only [Finset.mem_univ, true_and, Finset.mem_image, toricLogicalX]
    refine ⟨fun hi ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · by_cases hex : ∃ y : Fin L, i = toricHorizIdx L 0 y
      · exact hex.imp fun _ h ↦ h.symm
      · simp [hex] at hi
    · subst hy
      have hex : ∃ y' : Fin L, toricHorizIdx L 0 y = toricHorizIdx L 0 y' := ⟨y, rfl⟩
      simp [hex]
  have hinj : Function.Injective (fun y : Fin L ↦ toricHorizIdx L 0 y) :=
    fun y₁ y₂ h ↦ (Prod.mk.inj (toricHorizIdx_injective L h)).2
  change (Finset.univ.filter fun i : Fin (2 * L * L) ↦ toricLogicalX L i ≠ 0).card = L
  rw [hsupp, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma exists_forall_eq_zero_of_hammingNorm_lt {L : ℕ}
    {v : Fin (2 * L * L) → ZMod 2} (hv : hammingNorm v < L)
    (f : Fin L → Fin L → Fin (2 * L * L))
    (hf : Function.Injective (fun p : Fin L × Fin L ↦ f p.1 p.2)) :
    ∃ a : Fin L, ∀ b : Fin L, v (f a b) = 0 := by
  by_contra h
  push Not at h
  choose g hg using h
  let S : Finset (Fin (2 * L * L)) := Finset.univ.filter fun i ↦ v i ≠ 0
  have hle : (Finset.univ : Finset (Fin L)).card ≤ S.card :=
    Finset.card_le_card_of_injOn (fun a ↦ f a (g a))
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg a⟩)
      (fun _ _ _ _ ha ↦ (Prod.mk.inj (hf ha)).1)
  rw [Finset.card_univ, Fintype.card_fin] at hle
  change S.card < L at hv
  omega

private lemma exists_potential_of_curl_zero {L : ℕ} [NeZero L]
    (v : Fin (2 * L * L) → ZMod 2) (hwt : hammingNorm v < L)
    (idxG idxH : Fin L → Fin L → Fin (2 * L * L))
    (hidxG : Function.Injective (fun p : Fin L × Fin L ↦ idxG p.1 p.2))
    (hidxH : Function.Injective (fun p : Fin L × Fin L ↦ idxH p.1 p.2))
    (hcurl : ∀ x y : Fin L, v (idxG x y) + v (idxG x (y + 1)) +
      v (idxH x y) + v (idxH (x + 1) y) = 0) :
    ∃ b : Fin L × Fin L → ZMod 2,
      (∀ x y : Fin L, b (x, y) + b (x, y + 1) = v (idxH x y)) ∧
      (∀ x y : Fin L, b (x, y) + b (x + 1, y) = v (idxG x y)) := by
  have hcol_const : ∀ x : Fin L, (∑ y : Fin L, v (idxH (x + 1) y)) =
      ∑ y : Fin L, v (idxH x y) := by
    intro x
    have hsum : (∑ y : Fin L, (v (idxG x y) + v (idxG x (y + 1)) +
        v (idxH x y) + v (idxH (x + 1) y))) = 0 := Finset.sum_eq_zero fun y _ ↦ hcurl x y
    have hshift : (∑ y : Fin L, v (idxG x (y + 1))) = ∑ y : Fin L, v (idxG x y) := by
      simpa using Equiv.sum_comp (Equiv.addRight (1 : Fin L)) (fun y ↦ v (idxG x y))
    simp only [Finset.sum_add_distrib] at hsum
    rw [hshift, CharTwo.add_self_eq_zero, zero_add, add_comm] at hsum
    exact (zmod2_add_eq_zero_iff _ _).mp hsum
  have hrow_const : ∀ y : Fin L, (∑ x : Fin L, v (idxG x (y + 1))) =
      ∑ x : Fin L, v (idxG x y) := by
    intro y
    have hsum : (∑ x : Fin L, (v (idxG x y) + v (idxG x (y + 1)) +
        v (idxH x y) + v (idxH (x + 1) y))) = 0 := Finset.sum_eq_zero fun x _ ↦ hcurl x y
    have hshift : (∑ x : Fin L, v (idxH (x + 1) y)) = ∑ x : Fin L, v (idxH x y) := by
      simpa using Equiv.sum_comp (Equiv.addRight (1 : Fin L)) (fun x ↦ v (idxH x y))
    simp only [Finset.sum_add_distrib] at hsum
    rw [add_assoc, add_assoc, hshift, CharTwo.add_self_eq_zero, add_zero, add_comm] at hsum
    exact (zmod2_add_eq_zero_iff _ _).mp hsum
  have hcol_zero : ∀ x : Fin L, ∑ y : Fin L, v (idxH x y) = 0 := by
    obtain ⟨x₀, hx₀⟩ := exists_forall_eq_zero_of_hammingNorm_lt hwt idxH hidxH
    exact fun x ↦ (eq_const_1d_of_add_one_eq (fun u ↦ ∑ y, v (idxH u y)) hcol_const x).trans
      ((eq_const_1d_of_add_one_eq (fun u ↦ ∑ y, v (idxH u y)) hcol_const x₀).symm.trans
        (Finset.sum_eq_zero fun y _ ↦ hx₀ y))
  have hrow_zero : ∀ y : Fin L, ∑ x : Fin L, v (idxG x y) = 0 := by
    have hinj : Function.Injective (fun p : Fin L × Fin L ↦ idxG p.2 p.1) :=
      fun p₁ p₂ hp ↦ Prod.swap_injective (hidxG hp)
    obtain ⟨y₀, hy₀⟩ := exists_forall_eq_zero_of_hammingNorm_lt hwt (fun y x ↦ idxG x y) hinj
    exact fun y ↦ (eq_const_1d_of_add_one_eq (fun w ↦ ∑ x, v (idxG x w)) hrow_const y).trans
      ((eq_const_1d_of_add_one_eq (fun w ↦ ∑ x, v (idxG x w)) hrow_const y₀).symm.trans
        (Finset.sum_eq_zero fun x _ ↦ hy₀ x))
  let b : Fin L × Fin L → ZMod 2 := fun (x, y) ↦
    (∑ i ∈ Finset.range x.1, v (idxG (Fin.ofNat L i) 0)) +
    (∑ j ∈ Finset.range y.1, v (idxH x (Fin.ofNat L j)))
  have hb_vert : ∀ x y : Fin L, b (x, y) + b (x, y + 1) = v (idxH x y) := by
    intro x y
    dsimp only [b]
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, zero_add, add_comm]
    exact prefixSum_add_succ (fun w ↦ v (idxH x w)) (hcol_zero x) y
  have hb_horiz : ∀ x y : Fin L, b (x, y) + b (x + 1, y) = v (idxG x y) := by
    let e : Fin L → Fin L → ZMod 2 := fun x y ↦ b (x, y) + b (x + 1, y) + v (idxG x y)
    have he0 : ∀ x : Fin L, e x 0 = 0 := fun x ↦ by
      dsimp only [e, b]
      simp only [Fin.val_zero, Finset.range_zero, Finset.sum_empty, add_zero]
      rw [add_comm (∑ i ∈ Finset.range x.1, _) (∑ i ∈ Finset.range (x + 1).1, _),
        prefixSum_add_succ (fun u ↦ v (idxG u 0)) (hrow_zero 0) x]
      exact CharTwo.add_self_eq_zero _
    have he_succ : ∀ x y : Fin L, e x (y + 1) = e x y := fun x y ↦
      (zmod2_add_eq_zero_iff _ _).mp (by
        have h1 := hb_vert x y
        have h2 := hb_vert (x + 1) y
        have hc := hcurl x y
        dsimp only [e]
        rw [← h1, ← h2] at hc
        convert hc using 1
        ring)
    exact fun x y ↦ (zmod2_add_eq_zero_iff _ _).mp
      ((eq_const_1d_of_add_one_eq (e x) (he_succ x) y).trans (he0 x))
  exact ⟨b, hb_vert, hb_horiz⟩

private lemma mem_zStabilizer_of_mulVec_toricCheckX {L : ℕ} [NeZero L]
    {v : Fin (2 * L * L) → ZMod 2} (hwt : hammingNorm v < L)
    (hmul : toricCheckX L *ᵥ v = 0) :
    v ∈ (toricCSSCode L).zStabilizer := by
  let idxG : Fin L → Fin L → Fin (2 * L * L) := fun u w ↦ toricVertIdx L u (w - 1)
  let idxH : Fin L → Fin L → Fin (2 * L * L) := fun u w ↦ toricHorizIdx L (u - 1) w
  have hidxG : Function.Injective (fun p : Fin L × Fin L ↦ idxG p.1 p.2) := by
    rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ hp
    have hpr := Prod.mk.inj (toricVertIdx_injective L hp)
    exact Prod.ext hpr.1 (sub_left_injective hpr.2)
  have hidxH : Function.Injective (fun p : Fin L × Fin L ↦ idxH p.1 p.2) := by
    rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ hp
    have hpr := Prod.mk.inj (toricHorizIdx_injective L hp)
    exact Prod.ext (sub_left_injective hpr.1) hpr.2
  have hcurl : ∀ u w : Fin L,
      v (idxG u w) + v (idxG u (w + 1)) + v (idxH u w) + v (idxH (u + 1) w) = 0 := by
    intro u w
    have h0 := congrFun hmul (u, w)
    rw [mulVec_toricCheckX_apply, Pi.zero_apply] at h0
    dsimp only [idxG, idxH]
    simp only [add_sub_cancel_right]
    convert h0 using 1
    ring
  obtain ⟨b, hb_vert, hb_horiz⟩ :=
    exists_potential_of_curl_zero v hwt idxG idxH hidxG hidxH hcurl
  let a : Fin L × Fin L → ZMod 2 := fun (x, y) ↦ b (x + 1, y + 1)
  rw [InformationTheory.CSSCode.mem_zStabilizer_iff]
  refine ⟨a, ?_⟩
  change a ᵥ* toricCheckZ L = v
  ext i
  rcases toricIdx_cases L i with ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩
  · rw [vecMul_toricCheckZ_horiz]
    dsimp only [a]
    rw [sub_add_cancel, add_comm]
    simpa only [idxH, add_sub_cancel_right] using hb_vert (x + 1) y
  · rw [vecMul_toricCheckZ_vert]
    dsimp only [a]
    rw [sub_add_cancel, add_comm]
    simpa only [idxG, add_sub_cancel_right] using hb_horiz x (y + 1)

private lemma mem_xStabilizer_of_mulVec_toricCheckZ {L : ℕ} [NeZero L]
    {v : Fin (2 * L * L) → ZMod 2} (hwt : hammingNorm v < L)
    (hmul : toricCheckZ L *ᵥ v = 0) :
    v ∈ (toricCSSCode L).xStabilizer := by
  have hcurl : ∀ p q : Fin L,
      v (toricHorizIdx L p q) + v (toricHorizIdx L p (q + 1)) +
      v (toricVertIdx L p q) + v (toricVertIdx L (p + 1) q) = 0 := by
    intro p q
    have h0 := congrFun hmul (p, q)
    rwa [mulVec_toricCheckZ_apply, Pi.zero_apply] at h0
  obtain ⟨b, hb_vert, hb_horiz⟩ := exists_potential_of_curl_zero v hwt
    (toricHorizIdx L) (toricVertIdx L) (toricHorizIdx_injective L)
    (toricVertIdx_injective L) hcurl
  rw [InformationTheory.CSSCode.mem_xStabilizer_iff]
  refine ⟨b, ?_⟩
  change b ᵥ* toricCheckX L = v
  ext i
  rcases toricIdx_cases L i with ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩
  · exact vecMul_toricCheckX_horiz b x y ▸ hb_horiz x y
  · exact vecMul_toricCheckX_vert b x y ▸ hb_vert x y

/-- The periodic `L × L` toric code has exact quantum minimum distance `L` for every `L ≥ 1`. -/
theorem minDistance_toricCSSCode (L : ℕ) [NeZero L] :
    (toricCSSCode L).minDistance = L := by
  have hdim : 0 < (toricCSSCode L).logicalDim := by
    rw [logicalDim_toricCSSCode]
    omega
  apply le_antisymm
  · have hmem : toricLogicalX L ∈ (toricCSSCode L).nontrivialLogicalSet :=
      Or.inl ⟨toricLogicalX_mem_zCode L, toricLogicalX_notMem_xStabilizer L⟩
    calc (toricCSSCode L).minDistance
        ≤ hammingNorm (toricLogicalX L) := (toricCSSCode L).minDistance_le hmem
      _ = L := hammingNorm_toricLogicalX L
  · rw [(toricCSSCode L).le_minDistance_iff hdim]
    intro v hv
    by_contra hlt
    push Not at hlt
    rcases hv with ⟨hvZ, hvX⟩ | ⟨hvX, hvZ⟩
    · rw [SetLike.mem_coe, InformationTheory.CSSCode.mem_zCode_iff] at hvZ
      exact hvX (mem_xStabilizer_of_mulVec_toricCheckZ hlt hvZ)
    · rw [SetLike.mem_coe, InformationTheory.CSSCode.mem_xCode_iff] at hvX
      exact hvZ (mem_zStabilizer_of_mulVec_toricCheckX hlt hvX)

/-- For `L = 9`, `toricCSSCode 9` is a `⟦162, 2, 9⟧` quantum CSS code. -/
theorem toricCSSCode_nine_params :
    Fintype.card (Fin (2 * 9 * 9)) = 162 ∧
      (toricCSSCode 9).logicalDim = 2 ∧
      (toricCSSCode 9).minDistance = 9 :=
  ⟨card_toric_qubits_nine, logicalDim_toricCSSCode 9, minDistance_toricCSSCode 9⟩

end Papers.arxiv_2601_07240
