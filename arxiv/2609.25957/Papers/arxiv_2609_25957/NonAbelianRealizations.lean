module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapa Manna, Supriyo Dutta, Baby
   Bhattacharya, "Structural Characterizations and Algebraic Realizations of a Family of Regular
   Integral Graphs", arXiv:2609.25957, https://arxiv.org/abs/2609.25957. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2609_25957.AbelianRealizations

/-!
# Non-Abelian Realizations, Collisions, and the Inverse Problem

This module formalizes Subsections 5.1.2–5.1.3 and Figure `\label{order16-full}` of
`arXiv:2609.25957` inside `namespace Papers.arxiv_2609_25957`, under standard Lean axioms:

1. **Quaternion product families**:
   - `Q8ElemModel m`: `Q_8 × ℤ_2^{m-1}` is non-abelian and realizes `XGraph (2 ^ m) 3` for
     `1 ≤ m`, yielding non-isomorphic abelian and non-abelian realizations for `2 ≤ m`.
   - `NonAbelianModel a c b`: `Q_8^a × ℤ_4^c × ℤ_2^b` is non-abelian for `1 ≤ a` and realizes
     `XGraph (2 ^ (a + b + c)) (2 ^ (2 * a + c) - 1)`.
   - `non_abelian_range`: `XGraph (2 ^ m) (2 ^ d - 1)` admits a non-abelian realization for every
     `2 ≤ d ≤ 2 * m`.
2. **Index-two semidirect products and Figure
   `\label{order16-full}`**:
   - `IndexTwoSemidirect m θ hθ2`: `ℤ_2^{m-1} ⋊_θ ℤ_4` for an order-`2` automorphism `θ` (`3 ≤ m`)
     is non-abelian and realizes `XGraph (2 ^ m) 1`, with explicit witness `swapCoordMulAut m hm`.
   - `order16Group`: `ℤ_2^2 ⋊_θ ℤ_4` at `m = 3`, proving `|order16Group| = 16`, realization of
     `XGraph 8 1`, and the partition/adjacency decomposition of Figure `\label{order16-full}`
     (`H* ≅ \overline{K}_7`, all `56` cross edges to `G \ H`, and the four matching edges `4 K_2`
     inside `G \ H`).
3. **Collisions, summary, and inverse problem**:
   - Simultaneous abelian and non-abelian realizations across `3 ≤ m`, `1 ≤ d ≤ m`, all four
     clauses of Theorem `\label{realization_summary}`, and explicit non-isomorphic pairs with
     isomorphic and cospectral proper POE complement graphs.

## Main declarations

- `Papers.arxiv_2609_25957.Q8ElemModel`, `Papers.arxiv_2609_25957.Q_8_realization`,
  `Papers.arxiv_2609_25957.isEmpty_mulEquiv_abelianModel_q8ElemModel`,
  `Papers.arxiv_2609_25957.q8_abelian_nonabelian_collision`.
- `Papers.arxiv_2609_25957.NonAbelianModel`,
  `Papers.arxiv_2609_25957.general_nonabelian_realization`,
  `Papers.arxiv_2609_25957.non_abelian_range_case_one`,
  `Papers.arxiv_2609_25957.non_abelian_range_case_two`,
  `Papers.arxiv_2609_25957.non_abelian_range`,
  `Papers.arxiv_2609_25957.quaternion_abelian_nonabelian_collision`.
- `Papers.arxiv_2609_25957.semidirectAction`, `Papers.arxiv_2609_25957.IndexTwoSemidirect`,
  `Papers.arxiv_2609_25957.index_two_nonabelian_of_ne_one`,
  `Papers.arxiv_2609_25957.index_two_nonabelian`,
  `Papers.arxiv_2609_25957.swapCoordMulAut`,
  `Papers.arxiv_2609_25957.orderOf_swapCoordMulAut`.
- `Papers.arxiv_2609_25957.order16Group`, `Papers.arxiv_2609_25957.card_order16Group`,
  `Papers.arxiv_2609_25957.order16Group_realization`,
  `Papers.arxiv_2609_25957.order16LeftPart`, `Papers.arxiv_2609_25957.order16RightPart`,
  `Papers.arxiv_2609_25957.isIndepSet_order16LeftPart`,
  `Papers.arxiv_2609_25957.adj_order16LeftPart_rightPart`,
  `Papers.arxiv_2609_25957.order16RightPart_adj_iff`.
- `Papers.arxiv_2609_25957.index_two_collision`,
  `Papers.arxiv_2609_25957.full_collision_range`,
  `Papers.arxiv_2609_25957.realization_summary`,
  `Papers.arxiv_2609_25957.inverse_problem_witnesses`.

## Source correspondence

`Integral_graph.tex`, Subsections 5.1.2–5.1.3 (lines 672–843) and
Figure `\label{order16-full}` (lines 1702–1844):
- Theorem `\label{Q_8_realization}` (lines 674–683): `Q_8_realization`,
  `q8_abelian_nonabelian_collision`.
- Theorem `\label{general_nonabelian_realization}` (lines 686–700):
  `general_nonabelian_realization`.
- Corollary `\label{non-abelian_range}` (lines 702–730): `non_abelian_range`,
  `quaternion_abelian_nonabelian_collision`.
- Theorem `\label{index_two_nonabelian}` (lines 735–781): `index_two_nonabelian`,
  `swapCoordMulAut`, `orderOf_swapCoordMulAut`.
- Figure `\label{order16-full}` (lines 1702–1844): `order16Group`, `isIndepSet_order16LeftPart`,
  `adj_order16LeftPart_rightPart`, `order16RightPart_adj_iff`.
- Remarks `\label{index_two_collision}`, `\label{full_collision_range}` (lines 784–799):
  `index_two_collision`, `full_collision_range`.
- Theorem `\label{realization_summary}` (lines 801–831): `realization_summary`.
- Remark `\label{rem:inverse-problem}` (lines 834–842): `inverse_problem_witnesses`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25957

open SimpleGraph

/-! ### 1. Auxiliary Helpers and `Q_8` Arithmetic -/

section Helpers

/-- Scoped `Fintype` instance on a semidirect product of finite groups. -/
scoped instance instFintypeSemidirectProduct
    (N G : Type*) [Group N] [Group G] [Fintype N] [Fintype G] (φ : G →* MulAut N) :
    Fintype (N ⋊[φ] G) :=
  Fintype.ofEquiv (N × G) SemidirectProduct.equivProd.symm

private lemma isMulCommutative_of_mulEquiv {G K : Type*} [Group G] [Group K]
    (e : G ≃* K) (hG : IsMulCommutative G) : IsMulCommutative K := by
  refine ⟨⟨fun x y ↦ ?_⟩⟩
  apply e.symm.injective
  simp only [map_mul]
  exact hG.is_comm.comm (e.symm x) (e.symm y)

private lemma isEmpty_mulEquiv_of_comm_noncomm {G K : Type*} [Group G] [Group K]
    (hG : IsMulCommutative G) (hK : ¬ IsMulCommutative K) : IsEmpty (G ≃* K) :=
  ⟨fun e ↦ hK (isMulCommutative_of_mulEquiv e hG)⟩

private lemma not_isMulCommutative_of_mulEquiv {G K : Type*} [Group G] [Group K]
    (e : G ≃* K) (hG : ¬ IsMulCommutative G) : ¬ IsMulCommutative K :=
  fun hK ↦ hG (isMulCommutative_of_mulEquiv e.symm hK)

private lemma isPGroup_of_mulEquiv {p : ℕ} {G K : Type*} [Group G] [Group K]
    (e : G ≃* K) (hG : IsPGroup p G) : IsPGroup p K := by
  intro k
  obtain ⟨n, hn⟩ := hG (e.symm k)
  refine ⟨n, e.symm.injective ?_⟩
  simpa only [map_pow, map_one] using hn

private lemma pow_two_eq_one_of_orderOf_eq_two {G : Type*} [Group G] {g : G}
    (hg : orderOf g = 2) : g ^ 2 = 1 := by
  rw [← hg, pow_orderOf_eq_one]

private lemma two_le_two_pow_local {m : ℕ} (hm : 1 ≤ m) : 2 ≤ 2 ^ m := by
  calc
    2 = 2 ^ 1 := by decide
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm

private lemma even_two_pow_local {m : ℕ} (hm : 1 ≤ m) : Even (2 ^ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [pow_add, pow_one, even_iff_two_dvd]
  exact dvd_mul_left 2 (2 ^ k)

private lemma one_le_two_pow_sub_one_local {d : ℕ} (hd : 1 ≤ d) : 1 ≤ 2 ^ d - 1 := by
  have h2 : 2 ≤ 2 ^ d := two_le_two_pow_local hd
  omega

private lemma zmod_two_sq_eq_one_local (a : Multiplicative (ZMod 2)) : a ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  simp only [toAdd_pow, toAdd_one, nsmul_eq_mul, Nat.cast_ofNat]
  change (2 : ZMod 2) * a.toAdd = 0
  rw [show (2 : ZMod 2) = 0 by decide, zero_mul]

private lemma quaternionGroup_two_noncomm :
    (QuaternionGroup.a 1 : QuaternionGroup 2) * QuaternionGroup.xa 0 ≠
      QuaternionGroup.xa 0 * QuaternionGroup.a 1 := by
  decide

private lemma pow_four_eq_one_quaternionGroup_two (x : QuaternionGroup 2) : x ^ 4 = 1 := by
  have hexp : Monoid.exponent (QuaternionGroup 2) = 4 := by
    rw [QuaternionGroup.exponent]
    decide
  rw [← hexp]
  exact Monoid.pow_exponent_eq_one x

private lemma sq_eq_one_quaternionGroup_two_iff (x : QuaternionGroup 2) :
    x ^ 2 = 1 ↔ x = 1 ∨ x = QuaternionGroup.a 2 := by
  rcases x with i | i <;> fin_cases i <;> decide

private lemma mul_sq_eq_one_quaternionGroup_two {x y : QuaternionGroup 2}
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) : (x * y) ^ 2 = 1 := by
  rcases (sq_eq_one_quaternionGroup_two_iff x).mp hx with rfl | rfl <;>
    rcases (sq_eq_one_quaternionGroup_two_iff y).mp hy with rfl | rfl <;> decide

end Helpers

/-! ### 2. The `Q_8 × ℤ_2^{m-1}` Family (`Q_8_realization`) -/

section Q8Family

/-- Canonical non-abelian family `Q_8 × ℤ_2^{m-1}` realizing `XGraph (2 ^ m) 3` for `1 ≤ m`. -/
abbrev Q8ElemModel (m : ℕ) : Type :=
  QuaternionGroup 2 × (Fin (m - 1) → Multiplicative (ZMod 2))

/-- Order of `Q8ElemModel m`: `2 ^ (m + 2)` when `1 ≤ m`. -/
theorem natCard_q8ElemModel {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (Q8ElemModel m) = 2 ^ (m + 2) := by
  rw [Nat.card_prod, QuaternionGroup.nat_card 2, Nat.card_fun, Nat.card_fin]
  have hc2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [hc2, show 4 * 2 = 2 ^ 3 by decide, ← pow_add, show 3 + (m - 1) = m + 2 by omega]

/-- `Q8ElemModel m` is non-commutative for all `m : ℕ`. -/
theorem not_isMulCommutative_q8ElemModel (m : ℕ) :
    ¬ IsMulCommutative (Q8ElemModel m) := by
  intro hcomm
  apply quaternionGroup_two_noncomm
  exact congrArg Prod.fst
    (hcomm.is_comm.comm (QuaternionGroup.a 1, 1) (QuaternionGroup.xa 0, 1))

/-- Every element of `Q8ElemModel m` satisfies `x ^ 4 = 1`. -/
theorem pow_four_eq_one_q8ElemModel (m : ℕ) (x : Q8ElemModel m) : x ^ 4 = 1 := by
  ext i
  · exact pow_four_eq_one_quaternionGroup_two x.1
  · have h2 : (x.2 i) ^ 2 = 1 := zmod_two_sq_eq_one_local (x.2 i)
    calc
      (x.2 i) ^ 4 = ((x.2 i) ^ 2) ^ 2 := by rw [← pow_mul]
      _ = 1 := by rw [h2, one_pow]

/-- `Q8ElemModel m` has exponent `4`. -/
theorem exponent_q8ElemModel (m : ℕ) : Monoid.exponent (Q8ElemModel m) = 4 := by
  have hdvd : Monoid.exponent (Q8ElemModel m) ∣ 4 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr (pow_four_eq_one_q8ElemModel m)
  let g : Q8ElemModel m := (QuaternionGroup.xa 0, 1)
  have hg_ord : orderOf g = 4 := by
    have h4 : (4 : ℕ) ∣ orderOf g := by
      have hu : orderOf (QuaternionGroup.xa (0 : ZMod (2 * 2))) = 4 :=
        QuaternionGroup.orderOf_xa 0
      conv_lhs => rw [← hu]
      rw [orderOf_dvd_iff_pow_eq_one]
      let proj : Q8ElemModel m →* QuaternionGroup 2 := MonoidHom.fst _ _
      have hproj : proj g = QuaternionGroup.xa 0 := rfl
      rw [← hproj, ← map_pow, pow_orderOf_eq_one, map_one]
    have hdvd4 : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one (pow_four_eq_one_q8ElemModel m g)
    exact Nat.dvd_antisymm hdvd4 h4
  have h4_dvd : 4 ∣ Monoid.exponent (Q8ElemModel m) := by
    calc
      4 = orderOf g := hg_ord.symm
      _ ∣ Monoid.exponent (Q8ElemModel m) := Monoid.order_dvd_exponent g
  exact Nat.dvd_antisymm hdvd h4_dvd

/-- Characterization of `x ^ 2 = 1` in `Q8ElemModel m`: `x.1 ∈ {1, a 2}`. -/
theorem sq_eq_one_q8ElemModel_iff (m : ℕ) (x : Q8ElemModel m) :
    x ^ 2 = 1 ↔ x.1 = 1 ∨ x.1 = QuaternionGroup.a 2 := by
  constructor
  · intro hx
    have hx1 : x.1 ^ 2 = 1 := congrArg Prod.fst hx
    exact (sq_eq_one_quaternionGroup_two_iff x.1).mp hx1
  · intro hx1
    ext i
    · exact (sq_eq_one_quaternionGroup_two_iff x.1).mpr hx1
    · exact zmod_two_sq_eq_one_local (x.2 i)

/-- The `2`-torsion set `{x : Q8ElemModel m | x ^ 2 = 1}` is a subgroup of order `2 ^ m` and
index `4` for `1 ≤ m`. -/
theorem involutionSubgroup_q8ElemModel {m : ℕ} (hm : 1 ≤ m) :
    ∃ H : Subgroup (Q8ElemModel m),
      (H : Set (Q8ElemModel m)) = {x : Q8ElemModel m | x ^ 2 = 1} ∧
        Nat.card ↥H = 2 ^ m ∧ H.index = 4 := by
  have hclosed : ∀ x y : Q8ElemModel m, x ^ 2 = 1 → y ^ 2 = 1 → (x * y) ^ 2 = 1 := by
    intro x y hx hy
    rw [sq_eq_one_q8ElemModel_iff] at hx hy ⊢
    exact (sq_eq_one_quaternionGroup_two_iff _).mp
      (mul_sq_eq_one_quaternionGroup_two
        ((sq_eq_one_quaternionGroup_two_iff _).mpr hx)
        ((sq_eq_one_quaternionGroup_two_iff _).mpr hy))
  let H := involutionSubgroup (Q8ElemModel m) hclosed
  let e : ↥H ≃ Bool × (Fin (m - 1) → ZMod 2) :=
    { toFun := fun x ↦
        (decide (x.1.1 = QuaternionGroup.a 2), fun i ↦ (x.1.2 i).toAdd)
      invFun := fun p ↦
        ⟨(if p.1 then QuaternionGroup.a 2 else 1, fun i ↦ Multiplicative.ofAdd (p.2 i)),
          (sq_eq_one_q8ElemModel_iff m _).mpr (by cases p.1 <;> simp)⟩
      left_inv := fun ⟨⟨x₁, x₂⟩, hx⟩ ↦ by
        have hx' := (sq_eq_one_q8ElemModel_iff m ⟨x₁, x₂⟩).mp hx
        dsimp only at hx'
        apply Subtype.ext
        ext i
        · dsimp only
          rcases hx' with h1 | ha2
          · simp [h1, show (1 : QuaternionGroup 2) ≠ QuaternionGroup.a 2 by decide]
          · simp [ha2]
        · rfl
      right_inv := fun ⟨b, f⟩ ↦ by
        ext i
        · cases b <;> simp [show (1 : QuaternionGroup 2) ≠ QuaternionGroup.a 2 by decide]
        · rfl }
  have hcardH : Nat.card ↥H = 2 ^ m := by
    have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_fin, hbool, Nat.card_zmod,
      ← pow_succ']
    congr 1
    omega
  refine ⟨H, involutionSubgroup_def _ _, hcardH, ?_⟩
  have hmul := H.card_mul_index
  have hpow : 2 ^ (m + 2) = 2 ^ m * 4 := by
    rw [pow_add, show (2 : ℕ) ^ 2 = 4 by decide]
  rw [hcardH, natCard_q8ElemModel hm, hpow] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Nat.one_le_pow m 2 (by decide)) hmul

/-- Theorem `\label{Q_8_realization}`: for `m ≥ 1`, `Q8ElemModel m` (`Q_8 × ℤ_2^{m-1}`) is
non-abelian and realizes `XGraph (2 ^ m) 3`. -/
theorem Q_8_realization {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsMulCommutative (Q8ElemModel m) ∧
      IsPoeComplRealization (Q8ElemModel m) (XGraph (2 ^ m) 3) := by
  obtain ⟨H, hH, hcardH, hidxH⟩ := involutionSubgroup_q8ElemModel hm
  exact ⟨not_isMulCommutative_q8ElemModel m,
    forward_realization_of_card_index (exponent_q8ElemModel m) H hH hcardH hidxH⟩

/-- For every `m`, `AbelianModel 2 (m - 2)` and `Q8ElemModel m` are non-isomorphic. -/
theorem isEmpty_mulEquiv_abelianModel_q8ElemModel (m : ℕ) :
    IsEmpty (AbelianModel 2 (m - 2) ≃* Q8ElemModel m) :=
  isEmpty_mulEquiv_of_comm_noncomm inferInstance (not_isMulCommutative_q8ElemModel m)

/-- Non-isomorphic abelian and non-abelian realizations of `XGraph (2 ^ m) 3` for `2 ≤ m`. -/
theorem q8_abelian_nonabelian_collision {m : ℕ} (hm : 2 ≤ m) :
    IsEmpty (AbelianModel 2 (m - 2) ≃* Q8ElemModel m) ∧
      IsPoeComplRealization (AbelianModel 2 (m - 2)) (XGraph (2 ^ m) 3) ∧
      IsPoeComplRealization (Q8ElemModel m) (XGraph (2 ^ m) 3) :=
  ⟨isEmpty_mulEquiv_abelianModel_q8ElemModel m,
    by simpa using isPoeComplRealization_abelianModel (m := m) (d := 2) (by omega) (by decide) hm,
    (Q_8_realization (by omega)).2⟩

end Q8Family

/-! ### 3. General Non-Abelian Family `Q_8^a × ℤ_4^c × ℤ_2^b` and Range -/

section GeneralNonAbelianFamily

/-- Canonical non-abelian `2`-group family `Q_8^a × ℤ_4^c × ℤ_2^b` realizing
`XGraph (2 ^ (a + b + c)) (2 ^ (2 * a + c) - 1)` when `1 ≤ a`. -/
abbrev NonAbelianModel (a c b : ℕ) : Type :=
  (Fin a → QuaternionGroup 2) × AbelianModel c b

/-- Scoped `DecidableEq` instance on `NonAbelianModel a c b` keeping typeclass synthesis size
within `synthInstance.maxSize` on `{x : NonAbelianModel a c b // x ≠ 1}`. -/
scoped instance instDecidableEqNonAbelianModel (a c b : ℕ) :
    DecidableEq (NonAbelianModel a c b) :=
  instDecidableEqProd

/-- Order of `NonAbelianModel a c b` as a power of `2`: `2 ^ (3 * a + 2 * c + b)`. -/
theorem natCard_nonAbelianModel_eq_two_pow (a c b : ℕ) :
    Nat.card (NonAbelianModel a c b) = 2 ^ (3 * a + 2 * c + b) := by
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, QuaternionGroup.nat_card 2,
    natCard_abelianModel_eq_two_pow, show 4 * 2 = 2 ^ 3 by decide, ← pow_mul, ← pow_add]
  congr 1
  ring

/-- `NonAbelianModel a c b` is non-commutative whenever `1 ≤ a`. -/
theorem not_isMulCommutative_nonAbelianModel {a c b : ℕ} (ha : 1 ≤ a) :
    ¬ IsMulCommutative (NonAbelianModel a c b) := by
  intro hcomm
  let i₀ : Fin a := ⟨0, ha⟩
  let x₁ : NonAbelianModel a c b :=
    (fun i ↦ if i = i₀ then QuaternionGroup.a 1 else 1, 1)
  let x₂ : NonAbelianModel a c b :=
    (fun i ↦ if i = i₀ then QuaternionGroup.xa 0 else 1, 1)
  have hmul : (x₁ * x₂).1 i₀ = (x₂ * x₁).1 i₀ :=
    congrFun (congrArg Prod.fst (hcomm.is_comm.comm x₁ x₂)) i₀
  simp only [Prod.fst_mul, Pi.mul_apply, x₁, x₂, ↓reduceIte] at hmul
  exact quaternionGroup_two_noncomm hmul

/-- Every element of `NonAbelianModel a c b` satisfies `x ^ 4 = 1`. -/
theorem pow_four_eq_one_nonAbelianModel (a c b : ℕ) (x : NonAbelianModel a c b) :
    x ^ 4 = 1 := by
  ext i
  · exact pow_four_eq_one_quaternionGroup_two (x.1 i)
  · exact congrFun (congrArg Prod.fst (pow_four_eq_one_abelianModel c b x.2)) i
  · exact congrFun (congrArg Prod.snd (pow_four_eq_one_abelianModel c b x.2)) i

/-- When `1 ≤ a`, `NonAbelianModel a c b` has exponent `4`. -/
theorem exponent_nonAbelianModel {a c b : ℕ} (ha : 1 ≤ a) :
    Monoid.exponent (NonAbelianModel a c b) = 4 := by
  have hdvd : Monoid.exponent (NonAbelianModel a c b) ∣ 4 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr (pow_four_eq_one_nonAbelianModel a c b)
  let i₀ : Fin a := ⟨0, ha⟩
  let g : NonAbelianModel a c b := (fun i ↦ if i = i₀ then QuaternionGroup.xa 0 else 1, 1)
  have hg_ord : orderOf g = 4 := by
    have h4 : (4 : ℕ) ∣ orderOf g := by
      have hu : orderOf (QuaternionGroup.xa (0 : ZMod (2 * 2))) = 4 :=
        QuaternionGroup.orderOf_xa 0
      conv_lhs => rw [← hu]
      rw [orderOf_dvd_iff_pow_eq_one]
      let proj : NonAbelianModel a c b →* QuaternionGroup 2 :=
        (Pi.evalMonoidHom (fun _ : Fin a ↦ QuaternionGroup 2) i₀).comp (MonoidHom.fst _ _)
      have hproj : proj g = QuaternionGroup.xa 0 := by simp [proj, g]
      rw [← hproj, ← map_pow, pow_orderOf_eq_one, map_one]
    have hdvd4 : orderOf g ∣ 4 :=
      orderOf_dvd_of_pow_eq_one (pow_four_eq_one_nonAbelianModel a c b g)
    exact Nat.dvd_antisymm hdvd4 h4
  have h4_dvd : 4 ∣ Monoid.exponent (NonAbelianModel a c b) := by
    calc
      4 = orderOf g := hg_ord.symm
      _ ∣ Monoid.exponent (NonAbelianModel a c b) := Monoid.order_dvd_exponent g
  exact Nat.dvd_antisymm hdvd h4_dvd

/-- Characterization of `x ^ 2 = 1` in `NonAbelianModel a c b`. -/
theorem sq_eq_one_nonAbelianModel_iff (a c b : ℕ) (x : NonAbelianModel a c b) :
    x ^ 2 = 1 ↔
      (∀ i : Fin a, x.1 i = 1 ∨ x.1 i = QuaternionGroup.a 2) ∧
        (∀ j : Fin c, (x.2.1 j).toAdd = 0 ∨ (x.2.1 j).toAdd = 2) := by
  have hx2 : x ^ 2 = 1 ↔ (∀ i : Fin a, x.1 i ^ 2 = 1) ∧ x.2 ^ 2 = 1 := by
    constructor
    · intro h
      refine ⟨fun i ↦ congrFun (congrArg Prod.fst h) i, congrArg Prod.snd h⟩
    · rintro ⟨h1, h2⟩
      ext i
      · exact h1 i
      · exact congrFun (congrArg Prod.fst h2) i
      · exact congrFun (congrArg Prod.snd h2) i
  rw [hx2, sq_eq_one_abelianModel_iff]
  refine and_congr_left' (forall_congr' fun i ↦ sq_eq_one_quaternionGroup_two_iff (x.1 i))

/-- The `2`-torsion set `{x : NonAbelianModel a c b | x ^ 2 = 1}` is a subgroup of order
`2 ^ (a + b + c)` and index `2 ^ (2 * a + c)`. -/
theorem involutionSubgroup_nonAbelianModel (a c b : ℕ) :
    ∃ H : Subgroup (NonAbelianModel a c b),
      (H : Set (NonAbelianModel a c b)) = {x : NonAbelianModel a c b | x ^ 2 = 1} ∧
        Nat.card ↥H = 2 ^ (a + b + c) ∧ H.index = 2 ^ (2 * a + c) := by
  have hclosed : ∀ x y : NonAbelianModel a c b,
      x ^ 2 = 1 → y ^ 2 = 1 → (x * y) ^ 2 = 1 := by
    intro x y hx hy
    ext i
    · exact mul_sq_eq_one_quaternionGroup_two
        (congrFun (congrArg Prod.fst hx) i) (congrFun (congrArg Prod.fst hy) i)
    · have hx2 : x.2 ^ 2 = 1 := congrArg Prod.snd hx
      have hy2 : y.2 ^ 2 = 1 := congrArg Prod.snd hy
      have hxy2 : (x.2 * y.2) ^ 2 = 1 := by rw [mul_pow, hx2, hy2, one_mul]
      exact congrFun (congrArg Prod.fst hxy2) i
    · have hx2 : x.2 ^ 2 = 1 := congrArg Prod.snd hx
      have hy2 : y.2 ^ 2 = 1 := congrArg Prod.snd hy
      have hxy2 : (x.2 * y.2) ^ 2 = 1 := by rw [mul_pow, hx2, hy2, one_mul]
      exact congrFun (congrArg Prod.snd hxy2) i
  let H := involutionSubgroup (NonAbelianModel a c b) hclosed
  let e : ↥H ≃ (Fin a → Bool) × (Fin c → Bool) × (Fin b → ZMod 2) :=
    { toFun := fun x ↦
        (fun i ↦ decide (x.1.1 i = QuaternionGroup.a 2),
         fun j ↦ decide ((x.1.2.1 j).toAdd = 2),
         fun k ↦ (x.1.2.2 k).toAdd)
      invFun := fun p ↦
        ⟨(fun i ↦ if p.1 i then QuaternionGroup.a 2 else 1,
          (fun j ↦ Multiplicative.ofAdd (if p.2.1 j then 2 else 0),
           fun k ↦ Multiplicative.ofAdd (p.2.2 k))),
          (sq_eq_one_nonAbelianModel_iff a c b _).mpr
            ⟨fun i ↦ by dsimp only; split_ifs <;> simp,
             fun j ↦ by dsimp only; split_ifs <;> simp⟩⟩
      left_inv := fun ⟨⟨f, g₁, g₂⟩, hx⟩ ↦ by
        obtain ⟨hf, hg₁⟩ := (sq_eq_one_nonAbelianModel_iff a c b ⟨f, g₁, g₂⟩).mp hx
        dsimp only at hf hg₁
        apply Subtype.ext
        ext i
        · dsimp only
          rcases hf i with h1 | ha2
          · simp [h1, show (1 : QuaternionGroup 2) ≠ QuaternionGroup.a 2 by decide]
          · simp [ha2]
        · apply Multiplicative.toAdd.injective
          dsimp only
          rcases hg₁ i with h0 | h2
          · simp [h0, show (0 : ZMod 4) ≠ 2 by decide]
          · simp [h2]
        · rfl
      right_inv := fun ⟨p₁, p₂, p₃⟩ ↦ by
        ext i
        · cases p₁ i <;> simp [show (1 : QuaternionGroup 2) ≠ QuaternionGroup.a 2 by decide]
        · cases p₂ i <;> simp [show (0 : ZMod 4) ≠ 2 by decide]
        · rfl }
  have hcardH : Nat.card ↥H = 2 ^ (a + b + c) := by
    have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fun,
      Nat.card_fin, Nat.card_fin, Nat.card_fin, hbool, Nat.card_zmod, ← pow_add, ← pow_add]
    congr 1
    ring
  refine ⟨H, involutionSubgroup_def _ _, hcardH, ?_⟩
  have hmul := H.card_mul_index
  have hpow : 2 ^ (3 * a + 2 * c + b) = 2 ^ (a + b + c) * 2 ^ (2 * a + c) := by
    rw [← pow_add]
    congr 1
    ring
  rw [hcardH, natCard_nonAbelianModel_eq_two_pow, hpow] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Nat.one_le_pow (a + b + c) 2 (by decide)) hmul

/-- Theorem `\label{general_nonabelian_realization}`: for `a ≥ 1`, `NonAbelianModel a c b`
(`Q_8^a × ℤ_4^c × ℤ_2^b`) is non-abelian and realizes
`XGraph (2 ^ (a + b + c)) (2 ^ (2 * a + c) - 1)`. -/
theorem general_nonabelian_realization {a c b : ℕ} (ha : 1 ≤ a) :
    ¬ IsMulCommutative (NonAbelianModel a c b) ∧
      IsPoeComplRealization (NonAbelianModel a c b)
        (XGraph (2 ^ (a + b + c)) (2 ^ (2 * a + c) - 1)) := by
  obtain ⟨H, hH, hcardH, hidxH⟩ := involutionSubgroup_nonAbelianModel a c b
  have hpow : 1 ≤ 2 ^ (2 * a + c) := Nat.one_le_pow (2 * a + c) 2 (by decide)
  exact ⟨not_isMulCommutative_nonAbelianModel ha,
    forward_realization_of_card_index (exponent_nonAbelianModel ha) H hH hcardH
      (hidxH.trans (Nat.sub_add_cancel hpow).symm)⟩

/-- Case I of Corollary `\label{non-abelian_range}` (`2 ≤ d ≤ m + 1`):
`NonAbelianModel 1 (d - 2) (m + 1 - d)` is non-abelian and realizes `XGraph (2 ^ m) (2 ^ d - 1)`.
-/
theorem non_abelian_range_case_one {m d : ℕ} (hd2 : 2 ≤ d) (hdm : d ≤ m + 1) :
    ¬ IsMulCommutative (NonAbelianModel 1 (d - 2) (m + 1 - d)) ∧
      IsPoeComplRealization (NonAbelianModel 1 (d - 2) (m + 1 - d))
        (XGraph (2 ^ m) (2 ^ d - 1)) := by
  have hm : 1 + (m + 1 - d) + (d - 2) = m := by omega
  have hd : 2 * 1 + (d - 2) = d := by omega
  have h := general_nonabelian_realization (a := 1) (c := d - 2) (b := m + 1 - d) le_rfl
  rw [hm, hd] at h
  exact h

/-- Case II of Corollary `\label{non-abelian_range}` (`m + 1 ≤ d ≤ 2 * m`):
`NonAbelianModel (d - m) (2 * m - d) 0` is non-abelian and realizes
`XGraph (2 ^ m) (2 ^ d - 1)`. -/
theorem non_abelian_range_case_two {m d : ℕ} (hmd : m + 1 ≤ d) (hdm : d ≤ 2 * m) :
    ¬ IsMulCommutative (NonAbelianModel (d - m) (2 * m - d) 0) ∧
      IsPoeComplRealization (NonAbelianModel (d - m) (2 * m - d) 0)
        (XGraph (2 ^ m) (2 ^ d - 1)) := by
  have ha : 1 ≤ d - m := by omega
  have hm : (d - m) + 0 + (2 * m - d) = m := by omega
  have hd : 2 * (d - m) + (2 * m - d) = d := by omega
  have h := general_nonabelian_realization (a := d - m) (c := 2 * m - d) (b := 0) ha
  rw [hm, hd] at h
  exact h

/-- Corollary `\label{non-abelian_range}`: for all `2 ≤ d ≤ 2 * m`, `XGraph (2 ^ m) (2 ^ d - 1)`
admits a finite non-abelian realization. -/
theorem non_abelian_range.{u} {m d : ℕ} (hd2 : 2 ≤ d) (hdm : d ≤ 2 * m) :
    ∃ (G : Type u) (_ : Group G) (_ : Fintype G),
      ¬ IsMulCommutative G ∧ IsPoeComplRealization G (XGraph (2 ^ m) (2 ^ d - 1)) := by
  by_cases hle : d ≤ m + 1
  · obtain ⟨hnc, hreal⟩ := non_abelian_range_case_one hd2 hle
    obtain ⟨G', hGrp, hFin, ⟨e⟩⟩ :=
      Finite.exists_type_univ_nonempty_mulEquiv.{0, u} (NonAbelianModel 1 (d - 2) (m + 1 - d))
    exact ⟨G', hGrp, hFin, not_isMulCommutative_of_mulEquiv e hnc, hreal.of_mulEquiv e⟩
  · obtain ⟨hnc, hreal⟩ := non_abelian_range_case_two (by omega) hdm
    obtain ⟨G', hGrp, hFin, ⟨e⟩⟩ :=
      Finite.exists_type_univ_nonempty_mulEquiv.{0, u} (NonAbelianModel (d - m) (2 * m - d) 0)
    exact ⟨G', hGrp, hFin, not_isMulCommutative_of_mulEquiv e hnc, hreal.of_mulEquiv e⟩

/-- `AbelianModel d b` and `NonAbelianModel a c b'` are never isomorphic when `1 ≤ a`. -/
theorem isEmpty_mulEquiv_abelianModel_nonAbelianModel {d b a c b' : ℕ} (ha : 1 ≤ a) :
    IsEmpty (AbelianModel d b ≃* NonAbelianModel a c b') :=
  isEmpty_mulEquiv_of_comm_noncomm inferInstance (not_isMulCommutative_nonAbelianModel ha)

/-- Explicit collision for `2 ≤ d ≤ m`: `AbelianModel d (m - d)` and
`NonAbelianModel 1 (d - 2) (m - d + 1)` are non-isomorphic yet both realize
`XGraph (2 ^ m) (2 ^ d - 1)`. -/
theorem quaternion_abelian_nonabelian_collision {m d : ℕ} (hd2 : 2 ≤ d) (hdm : d ≤ m) :
    IsEmpty (AbelianModel d (m - d) ≃* NonAbelianModel 1 (d - 2) (m - d + 1)) ∧
      IsPoeComplRealization (AbelianModel d (m - d)) (XGraph (2 ^ m) (2 ^ d - 1)) ∧
      IsPoeComplRealization (NonAbelianModel 1 (d - 2) (m - d + 1))
        (XGraph (2 ^ m) (2 ^ d - 1)) := by
  have hb : m + 1 - d = m - d + 1 := by omega
  refine ⟨isEmpty_mulEquiv_abelianModel_nonAbelianModel (by decide),
    isPoeComplRealization_abelianModel (by omega) (by omega) hdm, ?_⟩
  rw [← hb]
  exact (non_abelian_range_case_one hd2 (by omega)).2

end GeneralNonAbelianFamily

/-! ### 4. Index-Two Semidirect Products (`index_two_nonabelian`) -/

section IndexTwoSemidirect

/-- Action of `Multiplicative (ZMod 4)` on `Fin (m - 1) → Multiplicative (ZMod 2)` induced by an
automorphism `θ` satisfying `θ ^ 2 = 1`: `ofAdd k` acts trivially if `k` is even and by `θ` if
`k` is odd. -/
def semidirectAction {m : ℕ} (θ : MulAut (Fin (m - 1) → Multiplicative (ZMod 2)))
    (hθ2 : θ ^ 2 = 1) :
    Multiplicative (ZMod 4) →* MulAut (Fin (m - 1) → Multiplicative (ZMod 2)) where
  toFun x :=
    if ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (Multiplicative.toAdd x) = 0 then 1 else θ
  map_one' := by simp
  map_mul' x y := by
    let π : ZMod 4 →+ ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
    have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hcases (π x.toAdd) with hx0 | hx1 <;>
      rcases hcases (π y.toAdd) with hy0 | hy1
    · change (if π (x.toAdd + y.toAdd) = 0 then 1 else θ) =
        (if π x.toAdd = 0 then 1 else θ) * (if π y.toAdd = 0 then 1 else θ)
      rw [map_add, hx0, hy0, add_zero]
      simp
    · change (if π (x.toAdd + y.toAdd) = 0 then 1 else θ) =
        (if π x.toAdd = 0 then 1 else θ) * (if π y.toAdd = 0 then 1 else θ)
      rw [map_add, hx0, hy1, zero_add]
      simp
    · change (if π (x.toAdd + y.toAdd) = 0 then 1 else θ) =
        (if π x.toAdd = 0 then 1 else θ) * (if π y.toAdd = 0 then 1 else θ)
      rw [map_add, hx1, hy0, add_zero]
      simp
    · change (if π (x.toAdd + y.toAdd) = 0 then 1 else θ) =
        (if π x.toAdd = 0 then 1 else θ) * (if π y.toAdd = 0 then 1 else θ)
      have h2 : (1 + 1 : ZMod 2) = 0 := by decide
      have hθmul : θ * θ = 1 := by rw [← sq, hθ2]
      rw [map_add, hx1, hy1, h2]
      simp [hθmul]

/-- Definitional expansion of `semidirectAction`. -/
theorem semidirectAction_def {m : ℕ} (θ : MulAut (Fin (m - 1) → Multiplicative (ZMod 2)))
    (hθ2 : θ ^ 2 = 1) :
    (semidirectAction θ hθ2 :
        Multiplicative (ZMod 4) → MulAut (Fin (m - 1) → Multiplicative (ZMod 2))) =
      fun x ↦ if ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (Multiplicative.toAdd x) = 0
        then 1 else θ :=
  rfl

/-- Evaluation of `semidirectAction` at an arbitrary element of `Multiplicative (ZMod 4)`. -/
@[simp, grind =]
theorem semidirectAction_apply {m : ℕ} (θ : MulAut (Fin (m - 1) → Multiplicative (ZMod 2)))
    (hθ2 : θ ^ 2 = 1) (x : Multiplicative (ZMod 4)) :
    semidirectAction θ hθ2 x =
      if ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (Multiplicative.toAdd x) = 0
        then 1 else θ :=
  rfl

/-- Index-two semidirect product `ℤ_2^{m-1} ⋊_θ ℤ_4` realizing `XGraph (2 ^ m) 1` when `3 ≤ m`
and `orderOf θ = 2`. -/
abbrev IndexTwoSemidirect (m : ℕ) (θ : MulAut (Fin (m - 1) → Multiplicative (ZMod 2)))
    (hθ2 : θ ^ 2 = 1) : Type :=
  (Fin (m - 1) → Multiplicative (ZMod 2)) ⋊[semidirectAction θ hθ2] Multiplicative (ZMod 4)

/-- Order of `IndexTwoSemidirect m θ hθ2` for `1 ≤ m`: `2 ^ (m + 1)`. -/
theorem natCard_indexTwoSemidirect {m : ℕ} (hm : 1 ≤ m)
    (θ : MulAut (Fin (m - 1) → Multiplicative (ZMod 2))) (hθ2 : θ ^ 2 = 1) :
    Nat.card (IndexTwoSemidirect m θ hθ2) = 2 ^ (m + 1) := by
  rw [SemidirectProduct.card, Nat.card_fun, Nat.card_fin]
  have hc2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hc4 : Nat.card (Multiplicative (ZMod 4)) = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [hc2, hc4, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, show m - 1 + 2 = m + 1 by omega]

/-- `IndexTwoSemidirect m θ hθ2` is non-commutative whenever `θ ≠ 1`. -/
theorem not_isMulCommutative_indexTwoSemidirect_of_ne_one {m : ℕ}
    (θ : MulAut (Fin (m - 1) → Multiplicative (ZMod 2))) (hθ_ne : θ ≠ 1) (hθ2 : θ ^ 2 = 1) :
    ¬ IsMulCommutative (IndexTwoSemidirect m θ hθ2) := by
  intro hcomm
  have hne : ∃ v : Fin (m - 1) → Multiplicative (ZMod 2), θ v ≠ v := by
    by_contra h
    push Not at h
    exact hθ_ne (MulEquiv.ext h)
  obtain ⟨v, hv⟩ := hne
  let g : IndexTwoSemidirect m θ hθ2 := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  let u : IndexTwoSemidirect m θ hθ2 := SemidirectProduct.inl v
  have hgu : g * u = u * g := hcomm.is_comm.comm g u
  have hleft : (g * u).left = (u * g).left := congrArg SemidirectProduct.left hgu
  have hp1 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (1 : ZMod 4) ≠ 0 := by decide
  simp only [g, u, SemidirectProduct.mul_left, SemidirectProduct.left_inr,
    SemidirectProduct.right_inr, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
    one_mul, semidirectAction_apply, toAdd_ofAdd, toAdd_one, map_zero, hp1, ↓reduceIte,
    MulAut.one_apply] at hleft
  have hv1 : (1 : Fin (m - 1) → Multiplicative (ZMod 2)) = 1 := rfl
  rw [hv1, mul_one] at hleft
  exact hv hleft

private lemma zmod_four_sq_eq_one_iff (k : Multiplicative (ZMod 4)) :
    k ^ 2 = 1 ↔ ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) k.toAdd = 0 := by
  obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective k
  rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_pow, toAdd_one, nsmul_eq_mul, toAdd_ofAdd]
  change (2 : ZMod 4) * z = 0 ↔ ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) z = 0
  fin_cases z <;> decide

private lemma zmod_four_sq_eq_one_cases (k : Multiplicative (ZMod 4)) (hk : k ^ 2 = 1) :
    k = 1 ∨ k = Multiplicative.ofAdd 2 := by
  obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective k
  have hk' : (2 : ZMod 4) * z = 0 := by
    have h := congrArg Multiplicative.toAdd hk
    simpa [toAdd_pow, toAdd_one, nsmul_eq_mul] using h
  fin_cases z
  · exact Or.inl rfl
  · exfalso; revert hk'; decide
  · exact Or.inr rfl
  · exfalso; revert hk'; decide

/-- Characterization of `x ^ 2 = 1` in `IndexTwoSemidirect m θ hθ2`. -/
theorem sq_eq_one_indexTwoSemidirect_iff {m : ℕ}
    (θ : MulAut (Fin (m - 1) → Multiplicative (ZMod 2))) (hθ2 : θ ^ 2 = 1)
    (x : IndexTwoSemidirect m θ hθ2) :
    x ^ 2 = 1 ↔ x.right ^ 2 = 1 := by
  constructor
  · intro hx
    exact congrArg SemidirectProduct.right hx
  · intro hx
    have hpar : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x.right.toAdd = 0 :=
      (zmod_four_sq_eq_one_iff x.right).mp hx
    rw [sq]
    apply SemidirectProduct.ext
    · ext i
      simp only [SemidirectProduct.mul_left, semidirectAction_apply, hpar, ↓reduceIte,
        MulAut.one_apply, SemidirectProduct.one_left, Pi.mul_apply, Pi.one_apply]
      have hsq : (x.left i) ^ 2 = 1 := zmod_two_sq_eq_one_local (x.left i)
      rwa [sq] at hsq
    · rw [SemidirectProduct.mul_right, SemidirectProduct.one_right, ← sq]
      exact hx

/-- Every element of `IndexTwoSemidirect m θ hθ2` satisfies `x ^ 4 = 1`. -/
theorem pow_four_eq_one_indexTwoSemidirect {m : ℕ}
    (θ : MulAut (Fin (m - 1) → Multiplicative (ZMod 2))) (hθ2 : θ ^ 2 = 1)
    (x : IndexTwoSemidirect m θ hθ2) :
    x ^ 4 = 1 := by
  have hsq : x ^ 4 = (x ^ 2) ^ 2 := by rw [← pow_mul]
  rw [hsq, sq_eq_one_indexTwoSemidirect_iff]
  change (x.right ^ 2) ^ 2 = 1
  rw [← pow_mul]
  apply Multiplicative.toAdd.injective
  simp only [toAdd_pow, toAdd_one, nsmul_eq_mul]
  change (4 : ZMod 4) * x.right.toAdd = 0
  rw [show (4 : ZMod 4) = 0 by decide, zero_mul]

/-- `IndexTwoSemidirect m θ hθ2` has exponent `4`. -/
theorem exponent_indexTwoSemidirect {m : ℕ}
    (θ : MulAut (Fin (m - 1) → Multiplicative (ZMod 2))) (hθ2 : θ ^ 2 = 1) :
    Monoid.exponent (IndexTwoSemidirect m θ hθ2) = 4 := by
  have hdvd : Monoid.exponent (IndexTwoSemidirect m θ hθ2) ∣ 4 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr (pow_four_eq_one_indexTwoSemidirect θ hθ2)
  let g : IndexTwoSemidirect m θ hθ2 := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  have hg_ord : orderOf g = 4 := by
    have h4 : (4 : ℕ) ∣ orderOf g := by
      have hu : orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 := by
        rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
      conv_lhs => rw [← hu]
      rw [orderOf_dvd_iff_pow_eq_one]
      have hright : SemidirectProduct.rightHom g = Multiplicative.ofAdd (1 : ZMod 4) := rfl
      rw [← hright, ← map_pow, pow_orderOf_eq_one, map_one]
    have hdvd4 : orderOf g ∣ 4 :=
      orderOf_dvd_of_pow_eq_one (pow_four_eq_one_indexTwoSemidirect θ hθ2 g)
    exact Nat.dvd_antisymm hdvd4 h4
  have h4_dvd : 4 ∣ Monoid.exponent (IndexTwoSemidirect m θ hθ2) := by
    calc
      4 = orderOf g := hg_ord.symm
      _ ∣ Monoid.exponent (IndexTwoSemidirect m θ hθ2) := Monoid.order_dvd_exponent g
  exact Nat.dvd_antisymm hdvd h4_dvd

/-- The `2`-torsion set `{x : IndexTwoSemidirect m θ hθ2 | x ^ 2 = 1}` is a subgroup of order
`2 ^ m` and index `2` when `1 ≤ m`. -/
theorem involutionSubgroup_indexTwoSemidirect {m : ℕ} (hm : 1 ≤ m)
    (θ : MulAut (Fin (m - 1) → Multiplicative (ZMod 2))) (hθ2 : θ ^ 2 = 1) :
    ∃ H : Subgroup (IndexTwoSemidirect m θ hθ2),
      (H : Set (IndexTwoSemidirect m θ hθ2)) = {x | x ^ 2 = 1} ∧
        Nat.card ↥H = 2 ^ m ∧ H.index = 2 := by
  have hclosed : ∀ x y : IndexTwoSemidirect m θ hθ2,
      x ^ 2 = 1 → y ^ 2 = 1 → (x * y) ^ 2 = 1 := by
    intro x y hx hy
    rw [sq_eq_one_indexTwoSemidirect_iff] at hx hy ⊢
    change (x.right * y.right) ^ 2 = 1
    rw [mul_pow, hx, hy, one_mul]
  let H := involutionSubgroup (IndexTwoSemidirect m θ hθ2) hclosed
  let e : ↥H ≃ (Fin (m - 1) → ZMod 2) × Bool :=
    { toFun := fun x ↦
        (fun i ↦ (x.1.left i).toAdd, decide (x.1.right = Multiplicative.ofAdd 2))
      invFun := fun p ↦
        ⟨⟨fun i ↦ Multiplicative.ofAdd (p.1 i),
          if p.2 then Multiplicative.ofAdd 2 else 1⟩,
          (sq_eq_one_indexTwoSemidirect_iff θ hθ2 _).mpr
            (by
              cases p.2
              · simp only [Bool.false_eq_true, ↓reduceIte, one_pow]
              · simp only [↓reduceIte]
                decide)⟩
      left_inv := fun ⟨⟨v, k⟩, hx⟩ ↦ by
        have hk : k ^ 2 = 1 := (sq_eq_one_indexTwoSemidirect_iff θ hθ2 ⟨v, k⟩).mp hx
        apply Subtype.ext
        ext i
        · rfl
        · rcases zmod_four_sq_eq_one_cases k hk with rfl | rfl <;>
            simp [show (1 : Multiplicative (ZMod 4)) ≠ Multiplicative.ofAdd 2 by decide]
      right_inv := fun ⟨f, b⟩ ↦ by
        ext i
        · rfl
        · cases b <;>
            simp [show (1 : Multiplicative (ZMod 4)) ≠ Multiplicative.ofAdd 2 by decide] }
  have hcardH : Nat.card ↥H = 2 ^ m := by
    have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod, hbool,
      ← pow_succ]
    congr 1
    omega
  refine ⟨H, involutionSubgroup_def _ _, hcardH, ?_⟩
  have hmul := H.card_mul_index
  rw [hcardH, natCard_indexTwoSemidirect hm θ hθ2, pow_succ] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Nat.one_le_pow m 2 (by decide)) hmul

/-- Theorem `\label{index_two_nonabelian}` (involution-relation form): for `m ≥ 3` and
`θ ≠ 1` with `θ ^ 2 = 1`, `IndexTwoSemidirect m θ hθ2` is non-abelian and realizes
`XGraph (2 ^ m) 1`. -/
theorem index_two_nonabelian_of_ne_one {m : ℕ} (hm : 3 ≤ m)
    (θ : MulAut (Fin (m - 1) → Multiplicative (ZMod 2))) (hθ_ne : θ ≠ 1) (hθ2 : θ ^ 2 = 1) :
    ¬ IsMulCommutative (IndexTwoSemidirect m θ hθ2) ∧
      IsPoeComplRealization (IndexTwoSemidirect m θ hθ2) (XGraph (2 ^ m) 1) := by
  obtain ⟨H, hH, hcardH, hidxH⟩ := involutionSubgroup_indexTwoSemidirect (by omega) θ hθ2
  exact ⟨not_isMulCommutative_indexTwoSemidirect_of_ne_one θ hθ_ne hθ2,
    forward_realization_of_card_index (exponent_indexTwoSemidirect θ hθ2) H hH hcardH hidxH⟩

/-- Theorem `\label{index_two_nonabelian}`: for `m ≥ 3` and any automorphism `θ` of `ℤ_2^{m-1}`
of order `2`, `IndexTwoSemidirect m θ _` is non-abelian and realizes `XGraph (2 ^ m) 1`. -/
theorem index_two_nonabelian {m : ℕ} (hm : 3 ≤ m)
    (θ : MulAut (Fin (m - 1) → Multiplicative (ZMod 2))) (hθ_ord : orderOf θ = 2) :
    ¬ IsMulCommutative (IndexTwoSemidirect m θ
        ((congrArg (θ ^ ·) hθ_ord).symm.trans (pow_orderOf_eq_one θ))) ∧
      IsPoeComplRealization
        (IndexTwoSemidirect m θ ((congrArg (θ ^ ·) hθ_ord).symm.trans (pow_orderOf_eq_one θ)))
        (XGraph (2 ^ m) 1) := by
  have hθ_ne : θ ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hθ_ord
    omega
  exact index_two_nonabelian_of_ne_one hm θ hθ_ne
    ((congrArg (θ ^ ·) hθ_ord).symm.trans (pow_orderOf_eq_one θ))

/-- Explicit coordinate-swap automorphism of `ℤ_2^{m-1}` for `m ≥ 3` swapping coordinates `0` and
`1`. -/
def swapCoordMulAut (m : ℕ) (hm : 3 ≤ m) :
    MulAut (Fin (m - 1) → Multiplicative (ZMod 2)) where
  toFun f i := f (Equiv.swap (⟨0, by omega⟩ : Fin (m - 1)) ⟨1, by omega⟩ i)
  invFun f i := f (Equiv.swap (⟨0, by omega⟩ : Fin (m - 1)) ⟨1, by omega⟩ i)
  left_inv f := funext fun i ↦ by simp
  right_inv f := funext fun i ↦ by simp
  map_mul' f g := funext fun i ↦ rfl

/-- Definitional expansion of `swapCoordMulAut`. -/
theorem swapCoordMulAut_def (m : ℕ) (hm : 3 ≤ m) :
    (swapCoordMulAut m hm :
        (Fin (m - 1) → Multiplicative (ZMod 2)) →
          (Fin (m - 1) → Multiplicative (ZMod 2))) =
      fun f i ↦ f (Equiv.swap (⟨0, by omega⟩ : Fin (m - 1)) ⟨1, by omega⟩ i) :=
  rfl

/-- Evaluation of `swapCoordMulAut`. -/
@[simp, grind =]
theorem swapCoordMulAut_apply (m : ℕ) (hm : 3 ≤ m)
    (f : Fin (m - 1) → Multiplicative (ZMod 2)) (i : Fin (m - 1)) :
    swapCoordMulAut m hm f i =
      f (Equiv.swap (⟨0, by omega⟩ : Fin (m - 1)) ⟨1, by omega⟩ i) :=
  rfl

/-- `swapCoordMulAut m hm` is an involution (`θ ^ 2 = 1`). -/
theorem swapCoordMulAut_sq_eq_one (m : ℕ) (hm : 3 ≤ m) :
    swapCoordMulAut m hm ^ 2 = 1 := by
  ext f i
  simp [sq]

/-- `swapCoordMulAut m hm` is nontrivial (`θ ≠ 1`). -/
theorem swapCoordMulAut_ne_one (m : ℕ) (hm : 3 ≤ m) :
    swapCoordMulAut m hm ≠ 1 := by
  intro h1
  let f : Fin (m - 1) → Multiplicative (ZMod 2) :=
    fun i ↦ if i = ⟨0, by omega⟩ then Multiplicative.ofAdd 1 else 1
  have hf := congrFun (congrArg (fun φ ↦ φ f) h1) ⟨1, by omega⟩
  have hswap : Equiv.swap (⟨0, by omega⟩ : Fin (m - 1)) ⟨1, by omega⟩ ⟨1, by omega⟩ =
      ⟨0, by omega⟩ := Equiv.swap_apply_right _ _
  simp only [MulAut.one_apply, swapCoordMulAut_apply, hswap, f, ↓reduceIte] at hf
  have hne : (⟨1, by omega⟩ : Fin (m - 1)) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  simp only [hne, ↓reduceIte] at hf
  exact absurd (Multiplicative.ofAdd.injective hf) (by decide)

/-- `swapCoordMulAut m hm` has exact order `2` for every `m ≥ 3`. -/
theorem orderOf_swapCoordMulAut (m : ℕ) (hm : 3 ≤ m) :
    orderOf (swapCoordMulAut m hm) = 2 :=
  orderOf_eq_prime (swapCoordMulAut_sq_eq_one m hm) (swapCoordMulAut_ne_one m hm)

end IndexTwoSemidirect

/-! ### 5. Order-16 Graph Witness (Figure `\label{order16-full}`) -/

section Order16Figure

/-- Explicit order-16 non-abelian group `ℤ_2^2 ⋊_θ ℤ_4` from Figure `\label{order16-full}`. -/
abbrev order16Group : Type :=
  IndexTwoSemidirect 3 (swapCoordMulAut 3 (by decide)) (swapCoordMulAut_sq_eq_one 3 (by decide))

/-- `order16Group` has cardinality `16`. -/
theorem card_order16Group : Fintype.card order16Group = 16 := by
  rw [← Nat.card_eq_fintype_card, natCard_indexTwoSemidirect (by decide)]
  decide

/-- `order16Group` is non-abelian and realizes `XGraph 8 1`. -/
theorem order16Group_realization :
    ¬ IsMulCommutative order16Group ∧ IsPoeComplRealization order16Group (XGraph 8 1) := by
  have h := index_two_nonabelian_of_ne_one (m := 3) (by decide) (swapCoordMulAut 3 (by decide))
    (swapCoordMulAut_ne_one 3 (by decide)) (swapCoordMulAut_sq_eq_one 3 (by decide))
  rw [show (2 ^ 3 : ℕ) = 8 by decide] at h
  exact h

/-- Generator `a` in `ℤ_2^2 ⋊_θ ℤ_4` (`order16Group`). -/
def order16GenA : order16Group :=
  SemidirectProduct.inl fun i ↦ if i = 0 then Multiplicative.ofAdd 1 else 1

/-- Generator `b` in `ℤ_2^2 ⋊_θ ℤ_4` (`order16Group`). -/
def order16GenB : order16Group :=
  SemidirectProduct.inl fun i ↦ if i = 1 then Multiplicative.ofAdd 1 else 1

/-- Generator `g` of `ℤ_4` in `ℤ_2^2 ⋊_θ ℤ_4` (`order16Group`). -/
def order16GenG : order16Group :=
  SemidirectProduct.inr (Multiplicative.ofAdd 1)

private def mkO16 (a0 a1 : ZMod 2) (ak : ZMod 4) : order16Group :=
  ⟨fun i ↦ Multiplicative.ofAdd (if i = 0 then a0 else a1), Multiplicative.ofAdd ak⟩

private lemma mkO16_eq_iff {a0 a1 b0 b1 : ZMod 2} {ak bk : ZMod 4} :
    mkO16 a0 a1 ak = mkO16 b0 b1 bk ↔ a0 = b0 ∧ a1 = b1 ∧ ak = bk := by
  constructor
  · intro h
    have hl0 := congrArg (fun x : order16Group ↦ (x.left 0).toAdd) h
    have hl1 := congrArg (fun x : order16Group ↦ (x.left 1).toAdd) h
    have hr := congrArg (fun x : order16Group ↦ x.right.toAdd) h
    simp only [mkO16, toAdd_ofAdd, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at hl0 hl1 hr
    exact ⟨hl0, hl1, hr⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

private lemma one_eq_mkO16 : (1 : order16Group) = mkO16 0 0 0 := by
  ext i
  · fin_cases i <;> rfl
  · rfl

private lemma order16_eq_mkO16 (x : order16Group) :
    x = mkO16 (x.left 0).toAdd (x.left 1).toAdd x.right.toAdd := by
  rcases x with ⟨f, k⟩
  ext i
  · fin_cases i <;> rfl
  · rfl

private lemma mkO16_mul_even {a0 a1 b0 b1 : ZMod 2} {ak bk : ZMod 4}
    (hak : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) ak = 0) :
    mkO16 a0 a1 ak * mkO16 b0 b1 bk = mkO16 (a0 + b0) (a1 + b1) (ak + bk) := by
  apply SemidirectProduct.ext
  · ext i
    simp only [mkO16, SemidirectProduct.mul_left, semidirectAction_apply, toAdd_ofAdd, hak,
      ↓reduceIte, MulAut.one_apply, Pi.mul_apply, toAdd_mul]
    fin_cases i <;> simp
  · simp only [mkO16, SemidirectProduct.mul_right, ofAdd_add]

private lemma mkO16_mul_odd {a0 a1 b0 b1 : ZMod 2} {ak bk : ZMod 4}
    (hak : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) ak ≠ 0) :
    mkO16 a0 a1 ak * mkO16 b0 b1 bk = mkO16 (a0 + b1) (a1 + b0) (ak + bk) := by
  apply SemidirectProduct.ext
  · ext i
    simp only [mkO16, SemidirectProduct.mul_left, semidirectAction_apply, toAdd_ofAdd, hak,
      ↓reduceIte, swapCoordMulAut_apply, Pi.mul_apply, toAdd_mul]
    fin_cases i <;> simp
  · simp only [mkO16, SemidirectProduct.mul_right, ofAdd_add]

private lemma order16GenA_eq : order16GenA = mkO16 1 0 0 := by
  ext i; · fin_cases i <;> rfl
  · rfl

private lemma order16GenB_eq : order16GenB = mkO16 0 1 0 := by
  ext i; · fin_cases i <;> rfl
  · rfl

private lemma order16GenG_eq : order16GenG = mkO16 0 0 1 := by
  ext i; · fin_cases i <;> rfl
  · rfl

private lemma order16GenAB_eq : order16GenA * order16GenB = mkO16 1 1 0 := by
  rw [order16GenA_eq, order16GenB_eq, mkO16_mul_even (by decide)]
  simp

private lemma order16GenG2_eq : order16GenG ^ 2 = mkO16 0 0 2 := by
  rw [sq, order16GenG_eq, mkO16_mul_odd (by decide)]
  simp [show (1 + 1 : ZMod 4) = 2 by decide]

private lemma order16GenG3_eq : order16GenG ^ 3 = mkO16 0 0 3 := by
  rw [pow_succ, order16GenG2_eq, order16GenG_eq, mkO16_mul_even (by decide)]
  simp [show (2 + 1 : ZMod 4) = 3 by decide]

private lemma order16GenAG2_eq : order16GenA * order16GenG ^ 2 = mkO16 1 0 2 := by
  rw [order16GenA_eq, order16GenG2_eq, mkO16_mul_even (by decide)]
  simp

private lemma order16GenBG2_eq : order16GenB * order16GenG ^ 2 = mkO16 0 1 2 := by
  rw [order16GenB_eq, order16GenG2_eq, mkO16_mul_even (by decide)]
  simp

private lemma order16GenABG2_eq : order16GenA * order16GenB * order16GenG ^ 2 = mkO16 1 1 2 := by
  rw [order16GenAB_eq, order16GenG2_eq, mkO16_mul_even (by decide)]
  simp

private lemma order16GenAG_eq : order16GenA * order16GenG = mkO16 1 0 1 := by
  rw [order16GenA_eq, order16GenG_eq, mkO16_mul_even (by decide)]
  simp

private lemma order16GenBG3_eq : order16GenB * order16GenG ^ 3 = mkO16 0 1 3 := by
  rw [order16GenB_eq, order16GenG3_eq, mkO16_mul_even (by decide)]
  simp

private lemma order16GenBG_eq : order16GenB * order16GenG = mkO16 0 1 1 := by
  rw [order16GenB_eq, order16GenG_eq, mkO16_mul_even (by decide)]
  simp

private lemma order16GenAG3_eq : order16GenA * order16GenG ^ 3 = mkO16 1 0 3 := by
  rw [order16GenA_eq, order16GenG3_eq, mkO16_mul_even (by decide)]
  simp

private lemma order16GenABG_eq : order16GenA * order16GenB * order16GenG = mkO16 1 1 1 := by
  rw [order16GenAB_eq, order16GenG_eq, mkO16_mul_even (by decide)]
  simp

private lemma order16GenABG3_eq : order16GenA * order16GenB * order16GenG ^ 3 = mkO16 1 1 3 := by
  rw [order16GenAB_eq, order16GenG3_eq, mkO16_mul_even (by decide)]
  simp

/-- The `7`-element independent part `H* = {a, b, ab, g^2, ag^2, bg^2, abg^2}` from Figure
`\label{order16-full}`. -/
def order16LeftPart : Finset {y : order16Group // y ≠ 1} :=
  {⟨order16GenA, by
     intro h
     have h0 := congrArg (fun x : order16Group ↦ (x.left 0).toAdd) h
     simp [order16GenA] at h0⟩,
   ⟨order16GenB, by
     intro h
     have h1 := congrArg (fun x : order16Group ↦ (x.left 1).toAdd) h
     simp [order16GenB] at h1⟩,
   ⟨order16GenA * order16GenB, by
     intro h
     have h0 := congrArg (fun x : order16Group ↦ (x.left 0).toAdd) h
     simp [order16GenA, order16GenB, SemidirectProduct.mul_left] at h0⟩,
   ⟨order16GenG ^ 2, by
     intro h
     have hr : (order16GenG ^ 2).right.toAdd = 0 :=
       congrArg (fun x : order16Group ↦ x.right.toAdd) h
     revert hr; decide⟩,
   ⟨order16GenA * order16GenG ^ 2, by
     intro h
     have hr : (order16GenA * order16GenG ^ 2).right.toAdd = 0 :=
       congrArg (fun x : order16Group ↦ x.right.toAdd) h
     revert hr; decide⟩,
   ⟨order16GenB * order16GenG ^ 2, by
     intro h
     have hr : (order16GenB * order16GenG ^ 2).right.toAdd = 0 :=
       congrArg (fun x : order16Group ↦ x.right.toAdd) h
     revert hr; decide⟩,
   ⟨order16GenA * order16GenB * order16GenG ^ 2, by
     intro h
     have hr : (order16GenA * order16GenB * order16GenG ^ 2).right.toAdd = 0 :=
       congrArg (fun x : order16Group ↦ x.right.toAdd) h
     revert hr; decide⟩}

/-- The `8`-element matching part `G \ H = {g, g^3, ag, bg^3, bg, ag^3, abg, abg^3}` from
Figure `\label{order16-full}`. -/
def order16RightPart : Finset {y : order16Group // y ≠ 1} :=
  {⟨order16GenG, by
     intro h
     have hr : order16GenG.right.toAdd = 0 :=
       congrArg (fun x : order16Group ↦ x.right.toAdd) h
     revert hr; decide⟩,
   ⟨order16GenG ^ 3, by
     intro h
     have hr : (order16GenG ^ 3).right.toAdd = 0 :=
       congrArg (fun x : order16Group ↦ x.right.toAdd) h
     revert hr; decide⟩,
   ⟨order16GenA * order16GenG, by
     intro h
     have hr : (order16GenA * order16GenG).right.toAdd = 0 :=
       congrArg (fun x : order16Group ↦ x.right.toAdd) h
     revert hr; decide⟩,
   ⟨order16GenB * order16GenG ^ 3, by
     intro h
     have hr : (order16GenB * order16GenG ^ 3).right.toAdd = 0 :=
       congrArg (fun x : order16Group ↦ x.right.toAdd) h
     revert hr; decide⟩,
   ⟨order16GenB * order16GenG, by
     intro h
     have hr : (order16GenB * order16GenG).right.toAdd = 0 :=
       congrArg (fun x : order16Group ↦ x.right.toAdd) h
     revert hr; decide⟩,
   ⟨order16GenA * order16GenG ^ 3, by
     intro h
     have hr : (order16GenA * order16GenG ^ 3).right.toAdd = 0 :=
       congrArg (fun x : order16Group ↦ x.right.toAdd) h
     revert hr; decide⟩,
   ⟨order16GenA * order16GenB * order16GenG, by
     intro h
     have hr : (order16GenA * order16GenB * order16GenG).right.toAdd = 0 :=
       congrArg (fun x : order16Group ↦ x.right.toAdd) h
     revert hr; decide⟩,
   ⟨order16GenA * order16GenB * order16GenG ^ 3, by
     intro h
     have hr : (order16GenA * order16GenB * order16GenG ^ 3).right.toAdd = 0 :=
       congrArg (fun x : order16Group ↦ x.right.toAdd) h
     revert hr; decide⟩}

private def leftCodes : Finset (ZMod 2 × ZMod 2 × ZMod 4) :=
  {(1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 2), (1, 0, 2), (0, 1, 2), (1, 1, 2)}

private def rightCodes : Finset (ZMod 2 × ZMod 2 × ZMod 4) :=
  {(0, 0, 1), (0, 0, 3), (1, 0, 1), (0, 1, 3), (0, 1, 1), (1, 0, 3), (1, 1, 1), (1, 1, 3)}

private def rightMatches :
    Finset ((ZMod 2 × ZMod 2 × ZMod 4) × (ZMod 2 × ZMod 2 × ZMod 4)) :=
  {((0, 0, 1), (0, 0, 3)), ((0, 0, 3), (0, 0, 1)),
   ((1, 0, 1), (0, 1, 3)), ((0, 1, 3), (1, 0, 1)),
   ((0, 1, 1), (1, 0, 3)), ((1, 0, 3), (0, 1, 1)),
   ((1, 1, 1), (1, 1, 3)), ((1, 1, 3), (1, 1, 1))}

private def toO16 : ZMod 2 × ZMod 2 × ZMod 4 ↪ order16Group where
  toFun p := mkO16 p.1 p.2.1 p.2.2
  inj' p q h := by
    rcases p with ⟨a0, a1, ak⟩
    rcases q with ⟨b0, b1, bk⟩
    rw [mkO16_eq_iff] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl

private def valEmb : {y : order16Group // y ≠ 1} ↪ order16Group :=
  ⟨Subtype.val, Subtype.coe_injective⟩

private lemma map_valEmb_order16LeftPart :
    order16LeftPart.map valEmb = leftCodes.map toO16 := by
  simp only [order16LeftPart, leftCodes, Finset.map_insert, Finset.map_singleton]
  dsimp only [valEmb, toO16]
  simp only [Function.Embedding.coeFn_mk]
  rw [order16GenABG2_eq, order16GenAG2_eq, order16GenBG2_eq, order16GenAB_eq,
    order16GenG2_eq, order16GenA_eq, order16GenB_eq]
  rfl

private lemma map_valEmb_order16RightPart :
    order16RightPart.map valEmb = rightCodes.map toO16 := by
  simp only [order16RightPart, rightCodes, Finset.map_insert, Finset.map_singleton]
  dsimp only [valEmb, toO16]
  simp only [Function.Embedding.coeFn_mk]
  rw [order16GenABG3_eq, order16GenABG_eq, order16GenBG3_eq, order16GenAG3_eq,
    order16GenBG_eq, order16GenAG_eq, order16GenG3_eq, order16GenG_eq]
  rfl

/-- `order16LeftPart` has cardinality `7`. -/
theorem order16LeftPart_card : order16LeftPart.card = 7 := by
  rw [← Finset.card_map valEmb, map_valEmb_order16LeftPart, Finset.card_map]
  decide

/-- `order16RightPart` has cardinality `8`. -/
theorem order16RightPart_card : order16RightPart.card = 8 := by
  rw [← Finset.card_map valEmb, map_valEmb_order16RightPart, Finset.card_map]
  decide

/-- `order16LeftPart` and `order16RightPart` are disjoint. -/
theorem disjoint_order16LeftPart_order16RightPart :
    Disjoint order16LeftPart order16RightPart := by
  rw [← Finset.disjoint_map valEmb, map_valEmb_order16LeftPart, map_valEmb_order16RightPart,
    Finset.disjoint_map]
  decide

/-- `order16LeftPart` and `order16RightPart` partition the `15` non-identity vertices of
`order16Group`. -/
theorem order16LeftPart_union_rightPart :
    order16LeftPart ∪ order16RightPart = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_union_of_disjoint disjoint_order16LeftPart_order16RightPart,
    order16LeftPart_card, order16RightPart_card, card_nonidentity, card_order16Group]

private lemma order16Group_isPGroup_two : IsPGroup 2 order16Group :=
  isPGroup_two_of_exponent_eq_four (exponent_indexTwoSemidirect _ _)

private lemma mem_leftCodes_of_mem {u : {y : order16Group // y ≠ 1}}
    (hu : u ∈ order16LeftPart) : ∃ p ∈ leftCodes, mkO16 p.1 p.2.1 p.2.2 = u.1 := by
  have hmem : u.1 ∈ order16LeftPart.map valEmb := Finset.mem_map.mpr ⟨u, hu, rfl⟩
  rw [map_valEmb_order16LeftPart, Finset.mem_map] at hmem
  exact hmem

private lemma mem_rightCodes_of_mem {v : {y : order16Group // y ≠ 1}}
    (hv : v ∈ order16RightPart) : ∃ p ∈ rightCodes, mkO16 p.1 p.2.1 p.2.2 = v.1 := by
  have hmem : v.1 ∈ order16RightPart.map valEmb := Finset.mem_map.mpr ⟨v, hv, rfl⟩
  rw [map_valEmb_order16RightPart, Finset.mem_map] at hmem
  exact hmem

private lemma order16_mem_leftPart_sq {u : {y : order16Group // y ≠ 1}}
    (hu : u ∈ order16LeftPart) : u.1 ^ 2 = 1 := by
  obtain ⟨p, hp, hmk⟩ := mem_leftCodes_of_mem hu
  rw [sq_eq_one_indexTwoSemidirect_iff, ← hmk]
  have hfin : ∀ q ∈ leftCodes, (2 : ZMod 4) * q.2.2 = 0 := by decide
  apply Multiplicative.toAdd.injective
  simpa [mkO16, toAdd_pow, toAdd_one, nsmul_eq_mul] using hfin p hp

private lemma order16_mem_rightPart_sq_ne {v : {y : order16Group // y ≠ 1}}
    (hv : v ∈ order16RightPart) : v.1 ^ 2 ≠ 1 := by
  obtain ⟨p, hp, hmk⟩ := mem_rightCodes_of_mem hv
  rw [ne_eq, sq_eq_one_indexTwoSemidirect_iff, ← hmk]
  have hfin : ∀ q ∈ rightCodes, (2 : ZMod 4) * q.2.2 ≠ 0 := by decide
  intro h1
  apply hfin p hp
  have h' := congrArg Multiplicative.toAdd h1
  simpa [mkO16, toAdd_pow, toAdd_one, nsmul_eq_mul] using h'

/-- `order16LeftPart` (`H*`) is an independent set of size `7` in
`properPoeComplGraph order16Group`. -/
theorem isIndepSet_order16LeftPart :
    (properPoeComplGraph order16Group).IsIndepSet (order16LeftPart : Set _) := by
  rw [isIndepSet_iff_forall_not_adj]
  intro u v hu hv hadj
  rw [properPoeComplGraph_adj_iff_of_isPGroup_two order16Group_isPGroup_two] at hadj
  have hu2 : u.1 ^ 2 = 1 := order16_mem_leftPart_sq hu
  have hv2 : v.1 ^ 2 = 1 := order16_mem_leftPart_sq hv
  have hmul2 : (u.1 * v.1) ^ 2 = 1 := by
    rw [sq_eq_one_indexTwoSemidirect_iff] at hu2 hv2 ⊢
    change (u.1.right * v.1.right) ^ 2 = 1
    rw [mul_pow, hu2, hv2, one_mul]
  have hmul_ne : u.1 * v.1 ≠ 1 := by
    intro h1
    apply hadj.1
    apply Subtype.ext
    have huinv : u.1⁻¹ = u.1 := inv_eq_of_mul_eq_one_right (by simpa [sq] using hu2)
    exact ((eq_inv_of_mul_eq_one_right h1).trans huinv).symm
  exact hadj.2 (orderOf_eq_prime hmul2 hmul_ne)

/-- All `56` cross pairs `(u, v)` between `order16LeftPart` and `order16RightPart` are adjacent
in `properPoeComplGraph order16Group`. -/
theorem adj_order16LeftPart_rightPart :
    ∀ u ∈ order16LeftPart, ∀ v ∈ order16RightPart,
      (properPoeComplGraph order16Group).Adj u v := by
  intro u hu v hv
  rw [properPoeComplGraph_adj_iff_of_isPGroup_two order16Group_isPGroup_two]
  refine ⟨?_, ?_⟩
  · intro heq
    exact Finset.disjoint_left.mp disjoint_order16LeftPart_order16RightPart hu (heq ▸ hv)
  · intro hord
    have hmul2 : (u.1 * v.1) ^ 2 = 1 := pow_two_eq_one_of_orderOf_eq_two hord
    rw [sq_eq_one_indexTwoSemidirect_iff] at hmul2
    have hu2 : u.1.right ^ 2 = 1 :=
      (sq_eq_one_indexTwoSemidirect_iff _ _ u.1).mp (order16_mem_leftPart_sq hu)
    have hv2 : v.1.right ^ 2 = 1 := by
      have hr : (u.1 * v.1).right = u.1.right * v.1.right := rfl
      rw [hr, mul_pow, hu2, one_mul] at hmul2
      exact hmul2
    exact order16_mem_rightPart_sq_ne hv ((sq_eq_one_indexTwoSemidirect_iff _ _ v.1).mpr hv2)

/-- Exact count of cross pairs `(u, v) ∈ order16LeftPart ×ˢ order16RightPart`: `56`. -/
theorem card_order16_cross_pairs : (order16LeftPart ×ˢ order16RightPart).card = 56 := by
  rw [Finset.card_product, order16LeftPart_card, order16RightPart_card]

private lemma mkO16_inv_odd {a0 a1 : ZMod 2} {ak : ZMod 4}
    (hak : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) ak ≠ 0) :
    (mkO16 a0 a1 ak)⁻¹ = mkO16 a1 a0 (-ak) := by
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [mkO16_mul_odd hak, one_eq_mkO16, mkO16_eq_iff]
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  exact ⟨h2 a0, h2 a1, add_neg_cancel ak⟩

/-- Within `order16RightPart`, adjacency in `properPoeComplGraph order16Group` holds if and only
if `(u, v)` is one of the four matching pairs `(g, g^3)`, `(ag, bg^3)`, `(bg, ag^3)`,
`(abg, abg^3)` (Figure `\label{order16-full}`). -/
theorem order16RightPart_adj_iff :
    ∀ u ∈ order16RightPart, ∀ v ∈ order16RightPart,
      (properPoeComplGraph order16Group).Adj u v ↔
        ((u.1 = order16GenG ∧ v.1 = order16GenG ^ 3) ∨
          (u.1 = order16GenG ^ 3 ∧ v.1 = order16GenG) ∨
          (u.1 = order16GenA * order16GenG ∧ v.1 = order16GenB * order16GenG ^ 3) ∨
          (u.1 = order16GenB * order16GenG ^ 3 ∧ v.1 = order16GenA * order16GenG) ∨
          (u.1 = order16GenB * order16GenG ∧ v.1 = order16GenA * order16GenG ^ 3) ∨
          (u.1 = order16GenA * order16GenG ^ 3 ∧ v.1 = order16GenB * order16GenG) ∨
          (u.1 = order16GenA * order16GenB * order16GenG ∧
            v.1 = order16GenA * order16GenB * order16GenG ^ 3) ∨
          (u.1 = order16GenA * order16GenB * order16GenG ^ 3 ∧
            v.1 = order16GenA * order16GenB * order16GenG)) := by
  intro u hu v hv
  obtain ⟨p, hp, hu_mk⟩ := mem_rightCodes_of_mem hu
  obtain ⟨q, hq, hv_mk⟩ := mem_rightCodes_of_mem hv
  have hmul2 : (u.1 * v.1) ^ 2 = 1 := by
    rw [sq_eq_one_indexTwoSemidirect_iff, ← hu_mk, ← hv_mk]
    change (Multiplicative.ofAdd p.2.2 * Multiplicative.ofAdd q.2.2) ^ 2 = 1
    have hfin : ∀ a ∈ rightCodes, ∀ b ∈ rightCodes, (2 : ZMod 4) * a.2.2 + 2 * b.2.2 = 0 := by
      decide
    apply Multiplicative.toAdd.injective
    simpa [toAdd_pow, toAdd_mul, toAdd_one, nsmul_eq_mul] using hfin p hp q hq
  have hadj_mul : (u ≠ v ∧ orderOf (u.1 * v.1) ≠ 2) ↔ u.1⁻¹ = v.1 := by
    rw [← mul_eq_one_iff_inv_eq]
    constructor
    · rintro ⟨_, hne2⟩
      by_contra h1
      exact hne2 (orderOf_eq_prime hmul2 h1)
    · intro h1
      refine ⟨?_, by rw [h1, orderOf_one]; decide⟩
      intro heq
      apply order16_mem_rightPart_sq_ne hu
      have heqv : u.1 = v.1 := congrArg Subtype.val heq
      rw [sq]
      nth_rw 2 [heqv]
      exact h1
  rw [properPoeComplGraph_adj_iff_of_isPGroup_two order16Group_isPGroup_two, hadj_mul]
  have hodd : ∀ a ∈ rightCodes, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a.2.2 ≠ 0 := by
    decide
  rw [← hu_mk, ← hv_mk, mkO16_inv_odd (hodd p hp), order16GenABG3_eq, order16GenABG_eq,
    order16GenBG3_eq, order16GenAG3_eq, order16GenBG_eq, order16GenAG_eq, order16GenG3_eq,
    order16GenG_eq]
  simp only [mkO16_eq_iff]
  have hmatch : ∀ a ∈ rightCodes, ∀ b ∈ rightCodes,
      (a.2.1 = b.1 ∧ a.1 = b.2.1 ∧ -a.2.2 = b.2.2) ↔ (a, b) ∈ rightMatches := by
    decide
  rw [hmatch p hp q hq]
  simp only [rightMatches, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]

end Order16Figure

/-! ### 6. Collisions, Summary, and Inverse Problem -/

section SummaryAndInverseProblem

/-- Remark `\label{index_two_collision}` (parameterized form): for `m ≥ 3` and any order-`2`
automorphism `θ` of `ℤ_2^{m-1}`, `AbelianModel 1 (m - 1)` and `IndexTwoSemidirect m θ _` are
non-isomorphic yet both realize `XGraph (2 ^ m) 1`. -/
theorem index_two_collision_of_orderOf {m : ℕ} (hm : 3 ≤ m)
    (θ : MulAut (Fin (m - 1) → Multiplicative (ZMod 2))) (hθ_ord : orderOf θ = 2) :
    IsEmpty (AbelianModel 1 (m - 1) ≃*
        IndexTwoSemidirect m θ ((congrArg (θ ^ ·) hθ_ord).symm.trans (pow_orderOf_eq_one θ))) ∧
      IsPoeComplRealization (AbelianModel 1 (m - 1)) (XGraph (2 ^ m) 1) ∧
      IsPoeComplRealization
        (IndexTwoSemidirect m θ ((congrArg (θ ^ ·) hθ_ord).symm.trans (pow_orderOf_eq_one θ)))
        (XGraph (2 ^ m) 1) :=
  ⟨isEmpty_mulEquiv_of_comm_noncomm inferInstance
      (index_two_nonabelian hm θ hθ_ord).1,
    (by
      simpa using isPoeComplRealization_abelianModel (m := m) (d := 1) (by omega) le_rfl
        (by omega)),
    (index_two_nonabelian hm θ hθ_ord).2⟩

/-- Remark `\label{index_two_collision}`: for every `m ≥ 3`, `XGraph (2 ^ m) 1` admits both an
abelian realization `AbelianModel 1 (m - 1)` and a non-abelian realization
`IndexTwoSemidirect m (swapCoordMulAut m hm) _`, which are non-isomorphic. -/
theorem index_two_collision {m : ℕ} (hm : 3 ≤ m) :
    IsEmpty (AbelianModel 1 (m - 1) ≃*
        IndexTwoSemidirect m (swapCoordMulAut m hm) (swapCoordMulAut_sq_eq_one m hm)) ∧
      IsPoeComplRealization (AbelianModel 1 (m - 1)) (XGraph (2 ^ m) 1) ∧
      IsPoeComplRealization
        (IndexTwoSemidirect m (swapCoordMulAut m hm) (swapCoordMulAut_sq_eq_one m hm))
        (XGraph (2 ^ m) 1) :=
  index_two_collision_of_orderOf hm (swapCoordMulAut m hm) (orderOf_swapCoordMulAut m hm)

/-- Remark `\label{full_collision_range}`: for every `m ≥ 3` and `1 ≤ d ≤ m`,
`XGraph (2 ^ m) (2 ^ d - 1)` admits both an abelian realization and a non-abelian realization. -/
theorem full_collision_range.{u, v} {m d : ℕ} (hm : 3 ≤ m) (hd : 1 ≤ d) (hdm : d ≤ m) :
    ∃ (G₁ : Type u) (G₂ : Type v) (_ : CommGroup G₁) (_ : Fintype G₁) (_ : Group G₂)
        (_ : Fintype G₂),
      ¬ IsMulCommutative G₂ ∧ IsEmpty (G₁ ≃* G₂) ∧
        IsPoeComplRealization G₁ (XGraph (2 ^ m) (2 ^ d - 1)) ∧
        IsPoeComplRealization G₂ (XGraph (2 ^ m) (2 ^ d - 1)) := by
  by_cases hd1 : d = 1
  · subst hd1
    let H₂ := IndexTwoSemidirect m (swapCoordMulAut m hm) (swapCoordMulAut_sq_eq_one m hm)
    obtain ⟨hne, hreal1, hreal2⟩ := index_two_collision hm
    have hnc : ¬ IsMulCommutative H₂ :=
      (index_two_nonabelian hm (swapCoordMulAut m hm) (orderOf_swapCoordMulAut m hm)).1
    obtain ⟨G₁, hGrp₁, hFin₁, ⟨e₁⟩⟩ :=
      Finite.exists_type_univ_nonempty_mulEquiv.{0, u} (AbelianModel 1 (m - 1))
    let hComm₁ : CommGroup G₁ :=
      { hGrp₁ with mul_comm := fun x y ↦ e₁.symm.injective (by simp [mul_comm]) }
    obtain ⟨G₂, hGrp₂, hFin₂, ⟨e₂⟩⟩ :=
      Finite.exists_type_univ_nonempty_mulEquiv.{0, v} H₂
    exact ⟨G₁, G₂, hComm₁, hFin₁, hGrp₂, hFin₂, not_isMulCommutative_of_mulEquiv e₂ hnc,
      ⟨fun φ ↦ hne.false ((e₁.trans φ).trans e₂.symm)⟩,
      hreal1.of_mulEquiv e₁, hreal2.of_mulEquiv e₂⟩
  · have hd2 : 2 ≤ d := by omega
    obtain ⟨hne, hreal1, hreal2⟩ := quaternion_abelian_nonabelian_collision hd2 hdm
    have hnc : ¬ IsMulCommutative (NonAbelianModel 1 (d - 2) (m - d + 1)) := by
      have hb : m + 1 - d = m - d + 1 := by omega
      rw [← hb]
      exact (non_abelian_range_case_one hd2 (by omega)).1
    obtain ⟨G₁, hGrp₁, hFin₁, ⟨e₁⟩⟩ :=
      Finite.exists_type_univ_nonempty_mulEquiv.{0, u} (AbelianModel d (m - d))
    let hComm₁ : CommGroup G₁ :=
      { hGrp₁ with mul_comm := fun x y ↦ e₁.symm.injective (by simp [mul_comm]) }
    obtain ⟨G₂, hGrp₂, hFin₂, ⟨e₂⟩⟩ :=
      Finite.exists_type_univ_nonempty_mulEquiv.{0, v} (NonAbelianModel 1 (d - 2) (m - d + 1))
    exact ⟨G₁, G₂, hComm₁, hFin₁, hGrp₂, hFin₂, not_isMulCommutative_of_mulEquiv e₂ hnc,
      ⟨fun φ ↦ hne.false ((e₁.trans φ).trans e₂.symm)⟩,
      hreal1.of_mulEquiv e₁, hreal2.of_mulEquiv e₂⟩

/-- Theorem `\label{realization_summary}`: complete classification summary for realizability of
`XGraph (2 ^ m) (2 ^ d - 1)` (`1 ≤ m`, `1 ≤ d`):
1. Realizable as `D*(G)` for a finite `2`-group `G` when `1 ≤ d ≤ 2 * m`.
2. Admits an abelian realization iff `1 ≤ d ≤ m`, uniquely `AbelianModel d (m - d)` up to `≃*`.
3. Admits a non-abelian realization when `2 ≤ d ≤ 2 * m`.
4. Admits a non-abelian realization and no abelian realization when `m < d ≤ 2 * m`. -/
theorem realization_summary.{u} {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    (d ≤ 2 * m → ∃ (G : Type u) (_ : Group G) (_ : Fintype G),
        IsPGroup 2 G ∧ IsPoeComplRealization G (XGraph (2 ^ m) (2 ^ d - 1))) ∧
      (((∃ (G : Type u) (_ : CommGroup G) (_ : Fintype G),
          IsPoeComplRealization G (XGraph (2 ^ m) (2 ^ d - 1))) ↔ d ≤ m) ∧
        (∀ (G : Type u) [CommGroup G] [Finite G],
          IsPoeComplRealization G (XGraph (2 ^ m) (2 ^ d - 1)) →
            d ≤ m ∧ Nonempty (G ≃* AbelianModel d (m - d)))) ∧
      (2 ≤ d → d ≤ 2 * m → ∃ (G : Type u) (_ : Group G) (_ : Fintype G),
        ¬ IsMulCommutative G ∧ IsPoeComplRealization G (XGraph (2 ^ m) (2 ^ d - 1))) ∧
      (m < d → d ≤ 2 * m →
        (∃ (G : Type u) (_ : Group G) (_ : Fintype G),
          ¬ IsMulCommutative G ∧ IsPoeComplRealization G (XGraph (2 ^ m) (2 ^ d - 1))) ∧
        ¬ ∃ (G : Type u) (_ : CommGroup G) (_ : Fintype G),
          IsPoeComplRealization G (XGraph (2 ^ m) (2 ^ d - 1))) := by
  have h1 : d ≤ 2 * m → ∃ (G : Type u) (_ : Group G) (_ : Fintype G),
      IsPGroup 2 G ∧ IsPoeComplRealization G (XGraph (2 ^ m) (2 ^ d - 1)) := by
    intro hdm
    by_cases hle : d ≤ m
    · have hreal : IsPoeComplRealization (AbelianModel d (m - d))
          (XGraph (2 ^ m) (2 ^ d - 1)) :=
        isPoeComplRealization_abelianModel hm hd hle
      obtain ⟨h2G, _⟩ := converse_realization (two_le_two_pow_local hm)
        (even_two_pow_local hm) (one_le_two_pow_sub_one_local hd) hreal
      obtain ⟨G', hGrp, hFin, ⟨e⟩⟩ :=
        Finite.exists_type_univ_nonempty_mulEquiv.{0, u} (AbelianModel d (m - d))
      exact ⟨G', hGrp, hFin, isPGroup_of_mulEquiv e h2G, hreal.of_mulEquiv e⟩
    · have hd2 : 2 ≤ d := by omega
      obtain ⟨G, _, _, _, hreal⟩ := non_abelian_range.{u} hd2 hdm
      obtain ⟨h2G, _⟩ := converse_realization (two_le_two_pow_local hm)
        (even_two_pow_local hm) (one_le_two_pow_sub_one_local hd) hreal
      exact ⟨G, inferInstance, inferInstance, h2G, hreal⟩
  have h2 : ((∃ (G : Type u) (_ : CommGroup G) (_ : Fintype G),
      IsPoeComplRealization G (XGraph (2 ^ m) (2 ^ d - 1))) ↔ d ≤ m) ∧
      (∀ (G : Type u) [CommGroup G] [Finite G],
        IsPoeComplRealization G (XGraph (2 ^ m) (2 ^ d - 1)) →
          d ≤ m ∧ Nonempty (G ≃* AbelianModel d (m - d))) :=
    ⟨abelian_realization.{u} hm hd, fun G _ _ hreal ↦ abelian_realization_unique hm hd hreal⟩
  have h3 : 2 ≤ d → d ≤ 2 * m → ∃ (G : Type u) (_ : Group G) (_ : Fintype G),
      ¬ IsMulCommutative G ∧ IsPoeComplRealization G (XGraph (2 ^ m) (2 ^ d - 1)) :=
    fun hd2 hdm ↦ non_abelian_range.{u} hd2 hdm
  have h4 : m < d → d ≤ 2 * m →
      (∃ (G : Type u) (_ : Group G) (_ : Fintype G),
        ¬ IsMulCommutative G ∧ IsPoeComplRealization G (XGraph (2 ^ m) (2 ^ d - 1))) ∧
      ¬ ∃ (G : Type u) (_ : CommGroup G) (_ : Fintype G),
        IsPoeComplRealization G (XGraph (2 ^ m) (2 ^ d - 1)) := by
    intro hlt hdm
    refine ⟨non_abelian_range.{u} (by omega) hdm, ?_⟩
    intro hab
    have hle := (abelian_realization.{u} hm hd).mp hab
    omega
  exact ⟨h1, h2, h3, h4⟩

/-- Remark `\label{rem:inverse-problem}`: non-injectivity of `G ↦ D*(G)` up to graph isomorphism
and cospectrality on both explicit infinite families:
1. For `2 ≤ d ≤ m`: `G₁ = AbelianModel d (m - d)` and
   `G₂ = NonAbelianModel 1 (d - 2) (m - d + 1)`.
2. For `3 ≤ m`: `G₁ = AbelianModel 1 (m - 1)` and
   `G₂ = IndexTwoSemidirect m (swapCoordMulAut m hm) _`. -/
theorem inverse_problem_witnesses :
    (∀ (m d : ℕ), 2 ≤ d → d ≤ m →
      IsEmpty (AbelianModel d (m - d) ≃* NonAbelianModel 1 (d - 2) (m - d + 1)) ∧
        Nonempty (properPoeComplGraph (AbelianModel d (m - d)) ≃g
          properPoeComplGraph (NonAbelianModel 1 (d - 2) (m - d + 1))) ∧
        (properPoeComplGraph (AbelianModel d (m - d))).AreCospectral
          (properPoeComplGraph (NonAbelianModel 1 (d - 2) (m - d + 1))) ∧
        (properPoeComplGraph (AbelianModel d (m - d))).spectrumMultiset =
          (properPoeComplGraph (NonAbelianModel 1 (d - 2) (m - d + 1))).spectrumMultiset) ∧
    (∀ (m : ℕ) (hm : 3 ≤ m),
      IsEmpty (AbelianModel 1 (m - 1) ≃*
          IndexTwoSemidirect m (swapCoordMulAut m hm) (swapCoordMulAut_sq_eq_one m hm)) ∧
        Nonempty (properPoeComplGraph (AbelianModel 1 (m - 1)) ≃g
          properPoeComplGraph
            (IndexTwoSemidirect m (swapCoordMulAut m hm) (swapCoordMulAut_sq_eq_one m hm))) ∧
        (properPoeComplGraph (AbelianModel 1 (m - 1))).AreCospectral
          (properPoeComplGraph
            (IndexTwoSemidirect m (swapCoordMulAut m hm) (swapCoordMulAut_sq_eq_one m hm))) ∧
        (properPoeComplGraph (AbelianModel 1 (m - 1))).spectrumMultiset =
          (properPoeComplGraph
            (IndexTwoSemidirect m (swapCoordMulAut m hm)
              (swapCoordMulAut_sq_eq_one m hm))).spectrumMultiset) := by
  constructor
  · intro m d hd2 hdm
    obtain ⟨hne, ⟨φ₁⟩, ⟨φ₂⟩⟩ := quaternion_abelian_nonabelian_collision hd2 hdm
    let ψ : properPoeComplGraph (AbelianModel d (m - d)) ≃g
        properPoeComplGraph (NonAbelianModel 1 (d - 2) (m - d + 1)) :=
      φ₁.trans φ₂.symm
    exact ⟨hne, ⟨ψ⟩, ψ.areCospectral, ψ.spectrumMultiset_eq⟩
  · intro m hm
    obtain ⟨hne, ⟨φ₁⟩, ⟨φ₂⟩⟩ := index_two_collision hm
    let ψ : properPoeComplGraph (AbelianModel 1 (m - 1)) ≃g
        properPoeComplGraph
          (IndexTwoSemidirect m (swapCoordMulAut m hm) (swapCoordMulAut_sq_eq_one m hm)) :=
      φ₁.trans φ₂.symm
    exact ⟨hne, ⟨ψ⟩, ψ.areCospectral, ψ.spectrumMultiset_eq⟩

end SummaryAndInverseProblem

end Papers.arxiv_2609_25957
