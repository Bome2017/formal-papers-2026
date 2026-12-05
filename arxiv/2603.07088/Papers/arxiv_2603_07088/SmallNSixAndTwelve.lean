module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Arne Decadt, Yanni Dong, Tao
   Hu, Quanyu Tang, "On the maximum product of distances of diameter $2$ point sets",
   arXiv:2603.07088, https://arxiv.org/abs/2603.07088. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07088.Defs

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fin.Tuple.Basic
import Papers.arxiv_2603_07088.SmallNConfigs

/-!
# The $n = 6$ Construction, Dihedral Orbit Factorization, and $n = 12$ Equations

This module formalizes the explicit $n = 6$ configuration from Section 3.1, the dihedral
$D_3$-orbit product factorization `\eqref{eq:DeltaDihedral}`, and the $n = 12$ geometric
equations `\eqref{eq:z1-of-alpha}` from Section 3.3 of `arXiv:2603.07088` under standard Lean
axioms.

## Main declarations

- `hexagonSixConfig`, `isDiamTwoFeasible_hexagonSixConfig`,
  `normalizedDiscProd_hexagonSixConfig`, `hexagonSix_formula_eq`,
  `hexagonSixConfig_le_normalizedDeltaMax`: explicit $n = 6$ construction and lower bound
- `dihedralGenerators`, `dihedralOrbital`, `discProd_dihedralOrbital`:
  $D_3$-orbit product factorization `\eqref{eq:DeltaDihedral}`
- `dodecagon_cos_alpha_ge`, `dodecagon_z1_eq`, `dodecagon_z2_cubed_im_nonpos`:
  $n = 12$ parametrization `\eqref{eq:z1-of-alpha}` and sign identity for $z_2^3$

## Source correspondence

- `paper.tex`, `arXiv:2603.07088`:
  - Section 3.1 ($n = 6$ formula): `hexagonSixConfig`, `hexagonSixConfig_le_normalizedDeltaMax`
  - Section 3.2/3.3: `dihedralGenerators`, `dihedralOrbital`,
    `discProd_dihedralOrbital`
  - Section 3.3: `dodecagon_cos_alpha_ge`,
    `dodecagon_z1_eq`, `dodecagon_z2_cubed_im_nonpos`

## Formalization Notes

None.
-/

public section

open Filter Set Finset Complex Real
open scoped BigOperators

namespace Papers.arxiv_2603_07088

/-! ### 1. The Explicit $n = 6$ Construction -/

/-- The explicit $n = 6$ configuration from Section 3.1: `kiteConfig` augmented with
`(√3 - 1)(1 ± i)`. -/
noncomputable def hexagonSixConfig : Fin 6 → ℂ :=
  ![Real.sqrt 3 + Complex.I, 0, Real.sqrt 3 - Complex.I, 2,
    (Real.sqrt 3 - 1) * (1 + Complex.I), (Real.sqrt 3 - 1) * (1 - Complex.I)]

/-- Definitional unfolding of `hexagonSixConfig`. -/
theorem hexagonSixConfig_def :
    hexagonSixConfig =
      ![Real.sqrt 3 + Complex.I, 0, Real.sqrt 3 - Complex.I, 2,
        (Real.sqrt 3 - 1) * (1 + Complex.I), (Real.sqrt 3 - 1) * (1 - Complex.I)] := by rfl

/-- Componentwise evaluation of `hexagonSixConfig`. -/
@[simp] theorem hexagonSixConfig_apply (i : Fin 6) :
    hexagonSixConfig i =
      ![Real.sqrt 3 + Complex.I, 0, Real.sqrt 3 - Complex.I, 2,
        (Real.sqrt 3 - 1) * (1 + Complex.I), (Real.sqrt 3 - 1) * (1 - Complex.I)] i := by rfl

private lemma hexagonSix_sq_norm (i j : Fin 6) (hij : i < j) :
    ‖hexagonSixConfig i - hexagonSixConfig j‖ ^ 2 =
      if (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨
         (i = 1 ∧ j = 4) ∨ (i = 1 ∧ j = 5) ∨ (i = 2 ∧ j = 5) then
        (2 * Real.sqrt 3 - 2) ^ 2 / 2
      else if (i = 3 ∧ j = 4) ∨ (i = 3 ∧ j = 5) ∨ (i = 4 ∧ j = 5) then
        (2 * Real.sqrt 3 - 2) ^ 2
      else 4 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [norm_sq_complex]
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | (simp [hexagonSixConfig_def, Fin.ext_iff]; ring_nf; done)
    | (simp [hexagonSixConfig_def, Fin.ext_iff]; ring_nf; linarith [h3])

/-- The $n = 6$ configuration `hexagonSixConfig` is diameter-$2$ feasible. -/
theorem isDiamTwoFeasible_hexagonSixConfig : IsDiamTwoFeasible hexagonSixConfig := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h32 : 3 / 2 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hu : (2 * Real.sqrt 3 - 2) ^ 2 ≤ 4 := by ring_nf; linarith [h3, h32]
  refine isDiamTwoFeasible_of_lt_sq_le_four fun i j hij ↦ ?_
  rw [← norm_sq_complex, hexagonSix_sq_norm i j hij]
  split_ifs <;> linarith

/-- The $n = 6$ configuration satisfies $\overline{\Delta} = (2\sqrt{3} - 2)^{18} / 3^6$. -/
theorem normalizedDiscProd_hexagonSixConfig :
    normalizedDiscProd hexagonSixConfig = (2 * Real.sqrt 3 - 2) ^ 18 / 3 ^ 6 := by
  rw [normalizedDiscProd_def, discProd_eq_prod_lt_sq]
  have hcongr : (∏ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦ p.1 < p.2),
        ‖hexagonSixConfig p.1 - hexagonSixConfig p.2‖ ^ 2) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦ p.1 < p.2),
        if (p.1 = 0 ∧ p.2 = 3) ∨ (p.1 = 2 ∧ p.2 = 3) ∨ (p.1 = 0 ∧ p.2 = 4) ∨
           (p.1 = 1 ∧ p.2 = 4) ∨ (p.1 = 1 ∧ p.2 = 5) ∨ (p.1 = 2 ∧ p.2 = 5) then
          (2 * Real.sqrt 3 - 2) ^ 2 / 2
        else if (p.1 = 3 ∧ p.2 = 4) ∨ (p.1 = 3 ∧ p.2 = 5) ∨ (p.1 = 4 ∧ p.2 = 5) then
          (2 * Real.sqrt 3 - 2) ^ 2
        else (4 : ℝ) :=
    Finset.prod_congr rfl fun p hp ↦ hexagonSix_sq_norm p.1 p.2 (Finset.mem_filter.mp hp).2
  have hf6 : Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦ p.1 < p.2) =
      {(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4),
       (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)} := by decide
  rw [hcongr, hf6]
  iterate 14 rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]; simp only [Fin.ext_iff]; norm_num; ring

/-- Algebraic equivalence between the two forms of the $n = 6$ value in Section 3.1:
`((2 ^ 4 * (2 - Real.sqrt 3) * (Real.sqrt 3 - 1)) / 3) ^ 6 =`
`(2 * Real.sqrt 3 - 2) ^ 18 / 3 ^ 6`. -/
theorem hexagonSix_formula_eq :
    ((2 ^ 4 * (2 - Real.sqrt 3) * (Real.sqrt 3 - 1)) / 3) ^ 6 =
      (2 * Real.sqrt 3 - 2) ^ 18 / 3 ^ 6 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu : (2 * Real.sqrt 3 - 2) ^ 3 = 2 ^ 4 * (2 - Real.sqrt 3) * (Real.sqrt 3 - 1) := by
    ring_nf
    rw [show Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 by rw [pow_succ, h3]]
    nlinarith [h3]
  rw [← hu]; ring

/-- Lower bound $\overline{\Delta}_{\max}(6) \ge (2\sqrt{3} - 2)^{18} / 3^6$ (Section 3.1). -/
theorem hexagonSixConfig_le_normalizedDeltaMax :
    (2 * Real.sqrt 3 - 2) ^ 18 / 3 ^ 6 ≤ normalizedDeltaMax 6 := by
  rw [← normalizedDiscProd_hexagonSixConfig]
  exact normalizedDiscProd_le_normalizedDeltaMax isDiamTwoFeasible_hexagonSixConfig

/-! ### 2. Dihedral $D_3$-Orbit Factorization (`eq:DeltaDihedral`) -/

/-- The $2m$ generator points $A_m = \{z_0, z_1\} \cup \{z_k, \overline{z_k} : 2 \le k \le m\}$
with $z_0, z_1 \in \mathbb{R}$ and $(z_2, \dots, z_m)$ indexed by `Fin (m - 1)`. -/
noncomputable def dihedralGenerators {m : ℕ} (z₀ z₁ : ℝ) (z : Fin (m - 1) → ℂ) :
    Fin (2 * m) → ℂ := fun (i : Fin (2 * m)) ↦
  if h0 : (i : ℕ) = 0 then (z₀ : ℂ)
  else if h1 : (i : ℕ) = 1 then (z₁ : ℂ)
  else if (i : ℕ) % 2 = 0 then z ⟨((i : ℕ) - 2) / 2, by omega⟩
  else starRingEnd ℂ (z ⟨((i : ℕ) - 2) / 2, by omega⟩)

/-- Definitional unfolding of `dihedralGenerators`. -/
theorem dihedralGenerators_def {m : ℕ} (z₀ z₁ : ℝ) (z : Fin (m - 1) → ℂ) :
    dihedralGenerators z₀ z₁ z = fun (i : Fin (2 * m)) ↦
      if h0 : (i : ℕ) = 0 then (z₀ : ℂ)
      else if h1 : (i : ℕ) = 1 then (z₁ : ℂ)
      else if (i : ℕ) % 2 = 0 then z ⟨((i : ℕ) - 2) / 2, by omega⟩
      else starRingEnd ℂ (z ⟨((i : ℕ) - 2) / 2, by omega⟩) := by rfl

/-- The $6m$-point $D_3$-orbit $\widetilde{P} = \{\omega^t y : y \in A_m,\, t \in \{0, 1, 2\}\}$
with $\omega = e^{2\pi i / 3}$. -/
noncomputable def dihedralOrbital {m : ℕ} (z₀ z₁ : ℝ) (z : Fin (m - 1) → ℂ) :
    Fin (6 * m) → ℂ := fun idx ↦
  let p := (finProdFinEquiv.trans (finCongr (by ring : 3 * (2 * m) = 6 * m))).symm idx
  rootsOfUnity 3 p.1 * dihedralGenerators z₀ z₁ z p.2

/-- Definitional unfolding of `dihedralOrbital`. -/
theorem dihedralOrbital_def {m : ℕ} (z₀ z₁ : ℝ) (z : Fin (m - 1) → ℂ) :
    dihedralOrbital z₀ z₁ z = fun idx ↦
      let p := (finProdFinEquiv.trans (finCongr (by ring : 3 * (2 * m) = 6 * m))).symm idx
      rootsOfUnity 3 p.1 * dihedralGenerators z₀ z₁ z p.2 := by rfl

private noncomputable def discProdFintype {α : Type*} [Fintype α] [DecidableEq α]
    (g : α → ℂ) : ℝ :=
  ∏ a : α, ∏ b ∈ Finset.univ.erase a, ‖g a - g b‖

private lemma discProdFintype_eq_ite {α : Type*} [Fintype α] [DecidableEq α] (g : α → ℂ) :
    discProdFintype g = ∏ a : α, ∏ b : α, if a = b then 1 else ‖g a - g b‖ := by
  rw [discProdFintype]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [← Finset.mul_prod_erase (Finset.univ : Finset α)
    (fun b ↦ if a = b then (1 : ℝ) else ‖g a - g b‖) (Finset.mem_univ a)]
  simp only [ite_true, one_mul]
  exact Finset.prod_congr rfl fun b hb ↦
    (ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.mem_erase.mp hb).1).symm

private lemma discProdFintype_congr_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (f : β → ℂ) :
    discProdFintype f = discProdFintype (f ∘ e) := by
  rw [discProdFintype_eq_ite, discProdFintype_eq_ite]
  exact (Fintype.prod_equiv e _ _ fun a ↦ Fintype.prod_equiv e _ _ fun b ↦ by
    dsimp only [Function.comp_apply]; simp [e.injective.eq_iff]).symm

private lemma prod_sub_rootsOfUnity_three (X Y : ℂ) :
    (∏ t : Fin 3, (X - rootsOfUnity 3 t * Y)) = X ^ 3 - Y ^ 3 := by
  let ω : ℂ := rootsOfUnity 3 1
  have h0 : rootsOfUnity 3 0 = 1 := by simp [rootsOfUnity_def]
  have h2 : rootsOfUnity 3 2 = ω ^ 2 := by
    simp only [ω, rootsOfUnity_def, ← Complex.exp_nat_mul]; congr 1
    simp only [Fin.val_two, Fin.val_one, Nat.cast_ofNat, Nat.cast_one]; ring
  have hω3 : ω ^ 3 = 1 := rootsOfUnity_pow 3 1
  have hω1 : ω - 1 ≠ 0 := by
    rw [← h0]
    exact sub_ne_zero.mpr ((rootsOfUnity_injective 3).ne (by decide : (1 : Fin 3) ≠ 0))
  have h0mul : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
  have hcyc : ω ^ 2 + ω + 1 = 0 := (mul_eq_zero.mp h0mul).resolve_left hω1
  rw [Fin.prod_univ_three, h0, h2, one_mul]
  linear_combination (-X ^ 2 * Y + X * Y ^ 2) * hcyc + (X * Y ^ 2 - Y ^ 3) * hω3

private lemma discProdFintype_rootsOfUnity_three_mul {α : Type*} [Fintype α] [DecidableEq α]
    (a : α → ℂ) :
    discProdFintype (fun p : Fin 3 × α ↦ rootsOfUnity 3 p.1 * a p.2) =
      (∏ r : α, 27 * ‖a r‖ ^ 6) * (discProdFintype (fun r ↦ a r ^ 3)) ^ 3 := by
  classical
  rw [discProdFintype_eq_ite, discProdFintype_eq_ite, Fintype.prod_prod_type]
  dsimp only
  have hsplit : ∀ (t : Fin 3) (r : α),
      (∏ q : Fin 3 × α,
        if (t, r) = q then (1 : ℝ)
        else ‖rootsOfUnity 3 t * a r - rootsOfUnity 3 q.1 * a q.2‖) =
      (∏ t' : Fin 3,
        if t = t' then (1 : ℝ) else ‖rootsOfUnity 3 t - rootsOfUnity 3 t'‖ * ‖a r‖) *
        ∏ s : α, if r = s then (1 : ℝ) else ‖a r ^ 3 - a s ^ 3‖ := by
    intro t r; rw [Fintype.prod_prod_type, Finset.prod_comm]
    have hite : ∀ s : α, (∏ t' : Fin 3,
          if (t, r) = (t', s) then (1 : ℝ)
          else ‖rootsOfUnity 3 t * a r - rootsOfUnity 3 t' * a s‖) =
        (if r = s then
          (∏ t' : Fin 3,
            if t = t' then (1 : ℝ) else ‖rootsOfUnity 3 t - rootsOfUnity 3 t'‖ * ‖a r‖)
        else 1) * (if r = s then (1 : ℝ) else ‖a r ^ 3 - a s ^ 3‖) := by
      intro s; by_cases hrs : r = s
      · subst hrs; simp only [ite_true, mul_one, Prod.mk.injEq, and_true]
        refine Finset.prod_congr rfl fun t' _ ↦ ?_
        split_ifs <;> [rfl; rw [← sub_mul, norm_mul]]
      · simp only [hrs, ite_false, one_mul, Prod.mk.injEq, and_false]
        rw [← Complex.norm_prod, prod_sub_rootsOfUnity_three, mul_pow, rootsOfUnity_pow 3 t,
          one_mul]
    simp_rw [hite, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun (r : α) _ ↦ ?_
    have hpm : ∀ t : Fin 3,
        (∏ t' : Fin 3,
          if t = t' then (1 : ℝ) else ‖rootsOfUnity 3 t - rootsOfUnity 3 t'‖ * ‖a r‖) =
        (∏ t' : Fin 3, if t = t' then (1 : ℝ) else ‖rootsOfUnity 3 t - rootsOfUnity 3 t'‖) *
          ‖a r‖ ^ 2 := fun t ↦ by
      have h : ∀ t' : Fin 3,
          (if t = t' then (1 : ℝ) else ‖rootsOfUnity 3 t - rootsOfUnity 3 t'‖ * ‖a r‖) =
          (if t = t' then 1 else ‖rootsOfUnity 3 t - rootsOfUnity 3 t'‖) *
            (if t = t' then 1 else ‖a r‖) := fun t' ↦ by split_ifs <;> simp
      simp_rw [h, Finset.prod_mul_distrib]; congr 1
      fin_cases t <;> simp [Fin.prod_univ_three] <;> ring
    simp_rw [hpm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    have h27 : (∏ t : Fin 3, ∏ t' : Fin 3,
        if t = t' then (1 : ℝ) else ‖rootsOfUnity 3 t - rootsOfUnity 3 t'‖) = 27 := by
      have h := discProd_rootsOfUnity 3; rw [discProd_def] at h
      change discProdFintype (rootsOfUnity 3) = (3 : ℝ) ^ 3 at h
      rw [discProdFintype_eq_ite] at h
      rw [h]; norm_num
    rw [h27]; ring
  · rw [Finset.prod_comm]; simp_rw [Finset.prod_const, Finset.card_fin, ← Finset.prod_pow]

private lemma discProdFintype_sum_elim {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (f : α → ℂ) (g : β → ℂ) :
    discProdFintype (Sum.elim f g) =
      discProdFintype f * discProdFintype g * (∏ x : α, ∏ y : β, ‖f x - g y‖) ^ 2 := by
  rw [discProdFintype_eq_ite, discProdFintype_eq_ite, discProdFintype_eq_ite,
    Fintype.prod_sum_type]
  simp_rw [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, ite_false, Finset.prod_mul_distrib]
  have hcomm : (∏ y : β, ∏ x : α, ‖g y - f x‖) = ∏ x : α, ∏ y : β, ‖f x - g y‖ := by
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ norm_sub_rev _ _
  rw [hcomm]; ring

private lemma symm_prod_ite_eq_sq {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hsym : ∀ i j : Fin n, f i j = f j i) :
    (∏ k : Fin n, ∏ j : Fin n, if k = j then (1 : ℝ) else f k j) =
      (∏ k : Fin n, ∏ j ∈ Finset.univ.filter (fun j ↦ j < k), f k j) ^ 2 := by
  have hlt : ∀ k : Fin n, (∏ j : Fin n, if k = j then (1 : ℝ) else f k j) =
      (∏ j : Fin n, if j < k then f k j else 1) * (∏ j : Fin n, if k < j then f k j else 1) := by
    intro k; rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy j k with h1 | rfl | h2
    · simp [h1.ne', h1, not_lt_of_gt h1]
    · simp
    · simp [h2.ne, h2, not_lt_of_gt h2]
  simp_rw [hlt, Finset.prod_mul_distrib]
  have hswap : (∏ k : Fin n, ∏ j : Fin n, if k < j then f k j else 1) =
      ∏ k : Fin n, ∏ j : Fin n, if j < k then f k j else 1 := by
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun j _ ↦ by
      split_ifs <;> [exact hsym _ _; rfl]
  simp_rw [hswap, ← sq, Finset.prod_filter]

private lemma discProdFintype_conj_pairs {n : ℕ} (u : Fin n → ℂ) :
    discProdFintype (fun p : Fin n × Fin 2 ↦
        if p.2 = 0 then u p.1 else starRingEnd ℂ (u p.1)) =
      (∏ k : Fin n, ‖u k - starRingEnd ℂ (u k)‖ *
        ∏ j ∈ Finset.univ.filter (fun j ↦ j < k),
          ‖u k - u j‖ ^ 2 * ‖u k - starRingEnd ℂ (u j)‖ ^ 2) ^ 2 := by
  classical
  let g : Fin n × Fin 2 → ℂ := fun p ↦ if p.2 = 0 then u p.1 else starRingEnd ℂ (u p.1)
  change discProdFintype g = _
  rw [discProdFintype_eq_ite, Fintype.prod_prod_type]
  have hinner : ∀ k : Fin n, (∏ t : Fin 2, ∏ q : Fin n × Fin 2,
        if (k, t) = q then (1 : ℝ) else ‖g (k, t) - g q‖) =
      ‖u k - starRingEnd ℂ (u k)‖ ^ 2 *
        ∏ j : Fin n, if k = j then (1 : ℝ)
          else ‖u k - u j‖ ^ 2 * ‖u k - starRingEnd ℂ (u j)‖ ^ 2 := by
    intro k
    have hsep : ∀ t : Fin 2, (∏ q : Fin n × Fin 2,
          if (k, t) = q then (1 : ℝ) else ‖g (k, t) - g q‖) =
        (∏ s : Fin 2, if t = s then (1 : ℝ) else ‖g (k, t) - g (k, s)‖) *
          ∏ j : Fin n, if k = j then (1 : ℝ) else ∏ s : Fin 2, ‖g (k, t) - g (j, s)‖ := by
      intro t; rw [Fintype.prod_prod_type]
      have hite : ∀ j : Fin n, (∏ s : Fin 2,
            if (k, t) = (j, s) then (1 : ℝ) else ‖g (k, t) - g (j, s)‖) =
          (if k = j then ∏ s : Fin 2, if t = s then (1 : ℝ) else ‖g (k, t) - g (k, s)‖
            else 1) * (if k = j then 1 else ∏ s : Fin 2, ‖g (k, t) - g (j, s)‖) := fun j ↦ by
        by_cases hkj : k = j
        · subst hkj; simp [Prod.mk.injEq]
        · simp [hkj, Prod.mk.injEq]
      simp_rw [hite, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [hsep, Finset.prod_mul_distrib]
    congr 1
    · rw [Fin.prod_univ_two]; simp [g, norm_sub_rev, sq]
    · rw [Fin.prod_univ_two, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hkj : k = j
      · simp [hkj]
      · have h10_fin : (1 : Fin 2) ≠ 0 := by decide
        simp only [hkj, ite_false, Fin.prod_univ_two, g, ite_true, h10_fin]
        have h10 : ‖starRingEnd ℂ (u k) - u j‖ = ‖u k - starRingEnd ℂ (u j)‖ := by
          rw [← Complex.norm_conj, map_sub, Complex.conj_conj]
        have h11 : ‖starRingEnd ℂ (u k) - starRingEnd ℂ (u j)‖ = ‖u k - u j‖ := by
          rw [← Complex.norm_conj, map_sub, Complex.conj_conj, Complex.conj_conj]
        rw [h10, h11]; ring
  simp_rw [hinner, Finset.prod_mul_distrib]
  have hsym := symm_prod_ite_eq_sq
    (fun i j : Fin n ↦ ‖u i - u j‖ ^ 2 * ‖u i - starRingEnd ℂ (u j)‖ ^ 2) fun i j ↦ by
      have hswap : ‖u i - starRingEnd ℂ (u j)‖ = ‖u j - starRingEnd ℂ (u i)‖ := by
        rw [← Complex.norm_conj, map_sub, Complex.conj_conj, norm_sub_rev]
      rw [norm_sub_rev (u i) (u j), hswap]
  rw [hsym, Finset.prod_pow, ← mul_pow]
  congr 1; congr 1
  simp_rw [Finset.prod_mul_distrib]

private def dihedralGenEquiv {m : ℕ} (hm : 1 ≤ m) :
    Fin 2 ⊕ (Fin (m - 1) × Fin 2) ≃ Fin (2 * m) where
  toFun
    | Sum.inl 0 => ⟨0, by omega⟩
    | Sum.inl 1 => ⟨1, by omega⟩
    | Sum.inr (k, 0) => ⟨2 + 2 * k.1, by omega⟩
    | Sum.inr (k, 1) => ⟨2 + 2 * k.1 + 1, by omega⟩
  invFun (i : Fin (2 * m)) :=
    if h0 : (i : ℕ) = 0 then Sum.inl 0
    else if h1 : (i : ℕ) = 1 then Sum.inl 1
    else if (i : ℕ) % 2 = 0 then Sum.inr (⟨((i : ℕ) - 2) / 2, by omega⟩, 0)
    else Sum.inr (⟨((i : ℕ) - 2) / 2, by omega⟩, 1)
  left_inv x := by
    rcases x with i | ⟨⟨k, hk⟩, t⟩
    · fin_cases i <;> simp
    · fin_cases t <;> dsimp only <;> split_ifs with h0 h1 h2 <;> first
        | omega
        | (simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]; omega)
  right_inv i := by
    ext; dsimp only; split_ifs with h0 h1 h2
    · exact h0.symm
    · exact h1.symm
    · dsimp only; omega
    · dsimp only; omega

private lemma dihedralGenerators_comp_equiv {m : ℕ} (hm : 1 ≤ m) (z₀ z₁ : ℝ)
    (z : Fin (m - 1) → ℂ) (x : Fin 2 ⊕ (Fin (m - 1) × Fin 2)) :
    dihedralGenerators z₀ z₁ z (dihedralGenEquiv hm x) =
      Sum.elim (fun i : Fin 2 ↦ if i = 0 then (z₀ : ℂ) else (z₁ : ℂ))
        (fun p : Fin (m - 1) × Fin 2 ↦
          if p.2 = 0 then z p.1 else starRingEnd ℂ (z p.1)) x := by
  rcases x with i | ⟨⟨k, hk⟩, t⟩
  · fin_cases i
    · rw [dihedralGenerators_def]; rfl
    · rw [dihedralGenerators_def]
      dsimp only [dihedralGenEquiv, Equiv.coe_fn_mk]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp [h10]
  · fin_cases t
    · rw [dihedralGenerators_def]
      dsimp [dihedralGenEquiv]
      split_ifs with h0 h1 h2
      · omega
      · omega
      · congr 1; exact Fin.ext (by dsimp; omega)
      · omega
    · rw [dihedralGenerators_def]
      dsimp [dihedralGenEquiv]
      split_ifs with h1 h2
      · omega
      · omega
      · congr 2; exact Fin.ext (by dsimp; omega)

/-- Equation: exact algebraic factorization of
$\Delta(\widetilde{P})$ for a $6m$-point $D_3$-orbit generated by real $z_0, z_1$ and complex
$(z_2, \dots, z_m)$ ($m \ge 1$). -/
theorem discProd_dihedralOrbital {m : ℕ} (hm : 1 ≤ m) (z₀ z₁ : ℝ) (z : Fin (m - 1) → ℂ) :
    discProd (dihedralOrbital z₀ z₁ z) =
      ((3 : ℝ) ^ m * |z₀| * |z₁| * |z₀ ^ 3 - z₁ ^ 3| *
        ∏ k : Fin (m - 1),
          ‖z k‖ ^ 2 * ‖(z₀ : ℂ) ^ 3 - z k ^ 3‖ ^ 2 * ‖(z₁ : ℂ) ^ 3 - z k ^ 3‖ ^ 2 *
            ‖z k ^ 3 - starRingEnd ℂ (z k) ^ 3‖ *
            ∏ j ∈ Finset.univ.filter (fun j ↦ j < k),
              ‖z k ^ 3 - z j ^ 3‖ ^ 2 * ‖z k ^ 3 - starRingEnd ℂ (z j) ^ 3‖ ^ 2) ^ 6 := by
  let e1 : Fin 3 × Fin (2 * m) ≃ Fin (6 * m) :=
    finProdFinEquiv.trans (finCongr (by ring : 3 * (2 * m) = 6 * m))
  have h1 : discProd (dihedralOrbital z₀ z₁ z) =
      discProdFintype (fun p : Fin 3 × Fin (2 * m) ↦
        rootsOfUnity 3 p.1 * dihedralGenerators z₀ z₁ z p.2) := by
    rw [discProd_def]
    refine (discProdFintype_congr_equiv e1 (dihedralOrbital z₀ z₁ z)).trans ?_
    congr 1; funext p
    simp only [Function.comp_apply, dihedralOrbital_def, e1, Equiv.symm_apply_apply]
  rw [h1, discProdFintype_rootsOfUnity_three_mul]
  let e2 := dihedralGenEquiv hm
  let b : Fin 2 ⊕ (Fin (m - 1) × Fin 2) → ℂ :=
    Sum.elim (fun i : Fin 2 ↦ if i = 0 then (z₀ : ℂ) else (z₁ : ℂ))
      (fun p : Fin (m - 1) × Fin 2 ↦ if p.2 = 0 then z p.1 else starRingEnd ℂ (z p.1))
  have hb : dihedralGenerators z₀ z₁ z ∘ e2 = b :=
    funext (dihedralGenerators_comp_equiv hm z₀ z₁ z)
  have hprod_norm : (∏ r : Fin (2 * m), 27 * ‖dihedralGenerators z₀ z₁ z r‖ ^ 6) =
      ((3 : ℝ) ^ m * |z₀| * |z₁| * ∏ k : Fin (m - 1), ‖z k‖ ^ 2) ^ 6 := by
    rw [← Fintype.prod_equiv e2 (fun x ↦ 27 * ‖b x‖ ^ 6)
        (fun r ↦ 27 * ‖dihedralGenerators z₀ z₁ z r‖ ^ 6) (fun x ↦ by simp [← hb, e2]),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.prod_sum_type, Fin.prod_univ_two, Fintype.prod_prod_type]
    have h27 : (27 : ℝ) ^ (2 + (m - 1) * 2) = ((3 : ℝ) ^ m) ^ 6 := by
      have hm2 : 2 + (m - 1) * 2 = 2 * m := by omega
      rw [hm2, show (27 : ℝ) = 3 ^ 3 by norm_num, ← pow_mul, ← pow_mul]; congr 1; ring
    have hz01 : ‖b (Sum.inl 0)‖ ^ 6 * ‖b (Sum.inl 1)‖ ^ 6 = (|z₀| * |z₁|) ^ 6 := by
      simp [b, Complex.norm_real, mul_pow]
    have hzk : (∏ k : Fin (m - 1), ∏ t : Fin 2, ‖b (Sum.inr (k, t))‖ ^ 6) =
        (∏ k : Fin (m - 1), ‖z k‖ ^ 2) ^ 6 := by
      rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Fin.prod_univ_two]; simp [b]; ring
    rw [h27, hz01, hzk]; ring
  have hcube : (discProdFintype (fun r ↦ dihedralGenerators z₀ z₁ z r ^ 3)) ^ 3 =
      (|z₀ ^ 3 - z₁ ^ 3| *
        ∏ k : Fin (m - 1),
          ‖(z₀ : ℂ) ^ 3 - z k ^ 3‖ ^ 2 * ‖(z₁ : ℂ) ^ 3 - z k ^ 3‖ ^ 2 *
            ‖z k ^ 3 - starRingEnd ℂ (z k) ^ 3‖ *
            ∏ j ∈ Finset.univ.filter (fun j ↦ j < k),
              ‖z k ^ 3 - z j ^ 3‖ ^ 2 * ‖z k ^ 3 - starRingEnd ℂ (z j) ^ 3‖ ^ 2) ^ 6 := by
    have hfe : discProdFintype (fun r ↦ dihedralGenerators z₀ z₁ z r ^ 3) =
        discProdFintype (fun x ↦ b x ^ 3) := by
      rw [discProdFintype_congr_equiv e2 (fun r ↦ dihedralGenerators z₀ z₁ z r ^ 3)]
      congr 1; funext x; simp [← hb, e2]
    rw [hfe]
    have hsum_fn : (fun x : Fin 2 ⊕ (Fin (m - 1) × Fin 2) ↦ b x ^ 3) =
        Sum.elim (fun i : Fin 2 ↦ if i = 0 then (z₀ : ℂ) ^ 3 else (z₁ : ℂ) ^ 3)
          (fun p : Fin (m - 1) × Fin 2 ↦
            if p.2 = 0 then z p.1 ^ 3 else starRingEnd ℂ (z p.1 ^ 3)) := by
      funext x; rcases x with i | ⟨k, t⟩
      · fin_cases i <;> simp [b]
      · fin_cases t <;> simp [b, map_pow]
    rw [hsum_fn, discProdFintype_sum_elim, discProdFintype_conj_pairs (fun k ↦ z k ^ 3)]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hd2 : discProdFintype (fun i : Fin 2 ↦ if i = 0 then (z₀ : ℂ) ^ 3 else (z₁ : ℂ) ^ 3) =
        |z₀ ^ 3 - z₁ ^ 3| ^ 2 := by
      rw [discProdFintype, Fin.prod_univ_two, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
        show Finset.univ.erase (1 : Fin 2) = {0} by decide]
      simp only [ite_true, h10, ite_false, Finset.prod_singleton]
      rw [norm_sub_rev ((z₁ : ℂ) ^ 3),
        show (z₀ : ℂ) ^ 3 - (z₁ : ℂ) ^ 3 = ((z₀ ^ 3 - z₁ ^ 3 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, sq]
    have hcross : (∏ i : Fin 2, ∏ p : Fin (m - 1) × Fin 2,
          ‖(if i = 0 then (z₀ : ℂ) ^ 3 else (z₁ : ℂ) ^ 3) -
            (if p.2 = 0 then z p.1 ^ 3 else starRingEnd ℂ (z p.1 ^ 3))‖) =
        ∏ k : Fin (m - 1), ‖(z₀ : ℂ) ^ 3 - z k ^ 3‖ ^ 2 * ‖(z₁ : ℂ) ^ 3 - z k ^ 3‖ ^ 2 := by
      rw [Fin.prod_univ_two, Fintype.prod_prod_type, Fintype.prod_prod_type,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Fin.prod_univ_two, Fin.prod_univ_two]
      simp only [ite_true, h10, ite_false]
      have hc0 : ‖(z₀ : ℂ) ^ 3 - starRingEnd ℂ (z k ^ 3)‖ = ‖(z₀ : ℂ) ^ 3 - z k ^ 3‖ := by
        rw [← Complex.norm_conj, map_sub, map_pow, Complex.conj_ofReal, Complex.conj_conj]
      have hc1 : ‖(z₁ : ℂ) ^ 3 - starRingEnd ℂ (z k ^ 3)‖ = ‖(z₁ : ℂ) ^ 3 - z k ^ 3‖ := by
        rw [← Complex.norm_conj, map_sub, map_pow, Complex.conj_ofReal, Complex.conj_conj]
      rw [hc0, hc1]; ring
    rw [hd2, hcross]
    have hpair_prod : ∀ A B C : ℝ, (A ^ 2 * B ^ 2 * C ^ 2) ^ 3 = (A * C * B) ^ 6 := fun _ _ _ ↦ by
      ring
    rw [hpair_prod, mul_assoc]; congr 1
    rw [← Finset.prod_mul_distrib]; congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp_rw [← map_pow]; ring
  rw [hprod_norm, hcube, ← mul_pow]; congr 1
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  congr 1; exact Finset.prod_congr rfl fun k _ ↦ by ring

/-! ### 3. The $n = 12$ Equations (`eq:z1-of-alpha`) -/

/-- Diameter constraint $|z_2| \le 2 / \sqrt{3}$ with $z_2 = z_1 - 2e^{i\alpha}$ and
$0 < z_1 \le 2 / \sqrt{3}$ forces $\cos \alpha \ge \sqrt{3} / 2$ (Section 3.3). -/
theorem dodecagon_cos_alpha_ge {α z₁ : ℝ} (hz₁_pos : 0 < z₁) (hz₁_le : z₁ ≤ 2 / Real.sqrt 3)
    (hnorm : ‖(z₁ : ℂ) - 2 * Complex.exp ((α : ℂ) * Complex.I)‖ ≤ 2 / Real.sqrt 3) :
    Real.sqrt 3 / 2 ≤ Real.cos α := by
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm2 : ‖(z₁ : ℂ) - 2 * Complex.exp ((α : ℂ) * Complex.I)‖ ^ 2 ≤ 4 / 3 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rwa [div_pow, h3_sq, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
  have hid : ‖(z₁ : ℂ) - 2 * Complex.exp ((α : ℂ) * Complex.I)‖ ^ 2 =
      z₁ ^ 2 - 4 * z₁ * Real.cos α + 4 := by
    rw [norm_sq_complex, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.add_re, Complex.I_re, mul_zero, sub_zero, Complex.sub_im,
      Complex.ofReal_im, Complex.mul_im, Complex.add_im, Complex.I_im, mul_one, add_zero,
      zero_sub, zero_mul]
    nlinarith [Real.sin_sq_add_cos_sq α]
  have hquad : 0 ≤ (z₁ - 2 / Real.sqrt 3) * (z₁ - 4 / Real.sqrt 3) :=
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hz₁_le)
      (sub_nonpos.mpr (hz₁_le.trans (div_le_div_of_nonneg_right (by norm_num) h3_pos.le)))
  have hlin : 2 * Real.sqrt 3 * z₁ ≤ z₁ ^ 2 + 8 / 3 := by
    have hsq2 : (2 / Real.sqrt 3) * (4 / Real.sqrt 3) = 8 / 3 := by
      field_simp [h3_pos.ne']; ring_nf; rw [h3_sq]; norm_num
    have hsum : 2 / Real.sqrt 3 + 4 / Real.sqrt 3 = 2 * Real.sqrt 3 := by
      field_simp [h3_pos.ne']; ring_nf; rw [h3_sq]; ring
    nlinarith
  nlinarith

/-- Equation: for $\alpha \in (0, \pi / 6]$ and $z_1 \le 2 / \sqrt{3}$,
the $D_3$-link constraint $|z_2 - e^{4\pi i / 3} \overline{z_2}| = 2$ uniquely determines
$z_1(\alpha) = (4\sin(\pi / 3 + \alpha) - 2) / \sqrt{3} > 0$. -/
theorem dodecagon_z1_eq {α z₁ : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ Real.pi / 6)
    (hz₁_le : z₁ ≤ 2 / Real.sqrt 3)
    (hdist : ‖((z₁ : ℂ) - 2 * Complex.exp ((α : ℂ) * Complex.I)) -
      Complex.exp (4 * Real.pi * Complex.I / 3) *
        starRingEnd ℂ ((z₁ : ℂ) - 2 * Complex.exp ((α : ℂ) * Complex.I))‖ = 2) :
    z₁ = (4 * Real.sin (Real.pi / 3 + α) - 2) / Real.sqrt 3 ∧ 0 < z₁ := by
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hrot_norm : ‖Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  have hconj_exp : starRingEnd ℂ (Complex.exp ((α : ℂ) * Complex.I)) =
      Complex.exp ((-α : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj]; congr 1; simp
  have hexp_sum : Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (4 * Real.pi * Complex.I / 3) =
      Complex.exp (((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨1, ?_⟩; push_cast; ring
  have hsin_diff : ∀ t : ℝ, Complex.exp ((t : ℂ) * Complex.I) -
      Complex.exp (((-t : ℝ) : ℂ) * Complex.I) = 2 * (Real.sin t : ℂ) * Complex.I := fun t ↦ by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hmul : Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) *
      (((z₁ : ℂ) - 2 * Complex.exp ((α : ℂ) * Complex.I)) -
        Complex.exp (4 * Real.pi * Complex.I / 3) *
          starRingEnd ℂ ((z₁ : ℂ) - 2 * Complex.exp ((α : ℂ) * Complex.I))) =
      ((2 * z₁ * Real.sin (Real.pi / 3) - 4 * Real.sin (Real.pi / 3 + α) : ℝ) : ℂ) *
        Complex.I := by
    simp only [map_sub, Complex.conj_ofReal, map_mul, map_ofNat, hconj_exp]
    have h1 : Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((α : ℂ) * Complex.I) =
        Complex.exp (((Real.pi / 3 + α : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((-α : ℂ) * Complex.I) =
        Complex.exp (((-(Real.pi / 3 + α) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) * ((z₁ : ℂ) -
            2 * Complex.exp ((α : ℂ) * Complex.I) -
          Complex.exp (4 * Real.pi * Complex.I / 3) *
            ((z₁ : ℂ) - 2 * Complex.exp ((-α : ℂ) * Complex.I)))
        = (z₁ : ℂ) * (Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (4 * Real.pi * Complex.I / 3)) -
          2 * (Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((α : ℂ) * Complex.I) -
            Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (4 * Real.pi * Complex.I / 3) *
              Complex.exp ((-α : ℂ) * Complex.I)) := by ring
      _ = (z₁ : ℂ) * (Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I)) -
          2 * (Complex.exp (((Real.pi / 3 + α : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((-(Real.pi / 3 + α) : ℝ) : ℂ) * Complex.I)) := by
          rw [hexp_sum, h1, h2]
      _ = ((2 * z₁ * Real.sin (Real.pi / 3) - 4 * Real.sin (Real.pi / 3 + α) : ℝ) : ℂ) *
            Complex.I := by
          rw [show (-(Real.pi / 3) : ℝ) = -(Real.pi / 3) by rfl,
            hsin_diff (Real.pi / 3), hsin_diff (Real.pi / 3 + α)]
          push_cast; ring
  have habs : |4 * Real.sin (Real.pi / 3 + α) - Real.sqrt 3 * z₁| = 2 := by
    have hn := congr_arg norm hmul
    rw [norm_mul, hrot_norm, one_mul, hdist, norm_mul, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_eq_abs, Real.sin_pi_div_three, abs_sub_comm] at hn
    rw [show 2 * z₁ * (Real.sqrt 3 / 2) = Real.sqrt 3 * z₁ by ring] at hn
    exact hn.symm
  have hsin_gt : Real.sqrt 3 / 2 < Real.sin (Real.pi / 3 + α) := by
    rw [← Real.sin_pi_div_three]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
  have hle_sqrt3 : Real.sqrt 3 * z₁ ≤ 2 := by rwa [le_div_iff₀ h3_pos, mul_comm] at hz₁_le
  have h1 : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hpos_val : 4 * Real.sin (Real.pi / 3 + α) - Real.sqrt 3 * z₁ = 2 := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp habs with h | h
    · exact h
    · exfalso; nlinarith
  have hz1_eq : z₁ = (4 * Real.sin (Real.pi / 3 + α) - 2) / Real.sqrt 3 :=
    eq_div_of_mul_eq h3_pos.ne' (by linarith)
  refine ⟨hz1_eq, ?_⟩
  rw [hz1_eq]; exact div_pos (by nlinarith) h3_pos

/-- Imaginary-part sign and norm identity for $z_2^3$ when $0 < \alpha \le \pi / 6$ and
$z_1 \le 2 / \sqrt{3}$ (Section 3.3). -/
theorem dodecagon_z2_cubed_im_nonpos {α z₁ : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ Real.pi / 6)
    (hz₁_le : z₁ ≤ 2 / Real.sqrt 3) :
    let z₂ : ℂ := (z₁ : ℂ) - 2 * Complex.exp ((α : ℂ) * Complex.I)
    (z₂ ^ 3).im ≤ 0 ∧
      Complex.I * (z₂ ^ 3 - starRingEnd ℂ (z₂ ^ 3)) =
        (‖z₂ ^ 3 - starRingEnd ℂ (z₂ ^ 3)‖ : ℂ) := by
  intro z₂
  have hcos : Real.sqrt 3 / 2 ≤ Real.cos α := by
    rw [← Real.cos_pi_div_six]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hα_pos.le (by linarith) hα_le
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hre : z₂.re = z₁ - 2 * Real.cos α := by
    rw [show z₂ = (z₁ : ℂ) - 2 * Complex.exp ((α : ℂ) * Complex.I) from rfl,
      Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have him : z₂.im = -2 * Real.sin α := by
    rw [show z₂ = (z₁ : ℂ) - 2 * Complex.exp ((α : ℂ) * Complex.I) from rfl,
      Complex.exp_mul_I]
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  have hx_le : z₂.re ≤ -(1 / Real.sqrt 3) := by
    have hdiv : 2 / Real.sqrt 3 - Real.sqrt 3 = -(1 / Real.sqrt 3) := by
      field_simp [h3_pos.ne']; ring_nf; rw [h3_sq]; ring
    linarith
  have hx_sq : 1 / 3 ≤ z₂.re ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) (by linarith : 1 / Real.sqrt 3 ≤ -z₂.re) 2
    rwa [neg_sq, div_pow, one_pow, h3_sq] at hsq
  have hy_nonpos : z₂.im < 0 := by
    have hsin : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi hα_pos (lt_of_le_of_lt hα_le (by linarith [Real.pi_pos]))
    linarith
  have hy_sq : z₂.im ^ 2 ≤ 1 := by
    have hcs : Real.cos α ^ 2 ≥ 3 / 4 := by
      have hsq := pow_le_pow_left₀ (by positivity) hcos 2
      rwa [div_pow, h3_sq, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
    nlinarith [Real.sin_sq_add_cos_sq α]
  have him_cubed : (z₂ ^ 3).im ≤ 0 := by
    have hid : (z₂ ^ 3).im = z₂.im * (3 * z₂.re ^ 2 - z₂.im ^ 2) := by
      rw [show z₂ ^ 3 = ((z₂.re : ℂ) + (z₂.im : ℂ) * Complex.I) ^ 3 by rw [Complex.re_add_im z₂]]
      simp only [pow_three, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re,
        Complex.mul_im, Complex.add_im, Complex.ofReal_im, Complex.I_im]
      ring
    rw [hid]; exact mul_nonpos_of_nonpos_of_nonneg hy_nonpos.le (by linarith)
  refine ⟨him_cubed, ?_⟩
  set w := z₂ ^ 3
  have hw_sub : w - starRingEnd ℂ w = ((2 * w.im : ℝ) : ℂ) * Complex.I :=
    Complex.ext (by simp) (by simp; ring)
  rw [hw_sub]
  have hl : Complex.I * (((2 * w.im : ℝ) : ℂ) * Complex.I) = ((-2 * w.im : ℝ) : ℂ) := by
    calc Complex.I * (((2 * w.im : ℝ) : ℂ) * Complex.I)
        = ((2 * w.im : ℝ) : ℂ) * Complex.I ^ 2 := by ring
      _ = ((-2 * w.im : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
  have hr : (‖((2 * w.im : ℝ) : ℂ) * Complex.I‖ : ℂ) = ((-2 * w.im : ℝ) : ℂ) := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    push_cast; ring
  rw [hl, hr]

/-- Explicit sixth-root discriminant formula for the $n = 12$ ($m = 2$) dihedral family
(`paper.tex`, Section 3.3). -/
theorem dodecagon_discProd_sixth_root {α z₁ : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ Real.pi / 6)
    (hz₁_pos : 0 < z₁) (hz₁_le : z₁ ≤ 2 / Real.sqrt 3) :
    let z₂ : ℂ := (z₁ : ℂ) - 2 * Complex.exp ((α : ℂ) * Complex.I)
    let z₂' : ℂ := (z₁ : ℂ) - 2 * Complex.exp ((-(α : ℂ)) * Complex.I)
    ((discProd (dihedralOrbital (m := 2) (z₁ - 2) z₁ ![z₂]) ^ ((1 : ℝ) / 6) / 9 : ℝ) : ℂ) =
      ((2 - z₁ : ℝ) : ℂ) * (z₁ : ℂ) * ((6 * z₁ ^ 2 - 12 * z₁ + 8 : ℝ) : ℂ) *
        ((z₁ ^ 2 - 4 * z₁ * Real.cos α + 4 : ℝ) : ℂ) *
        ((4 * (3 * z₁ ^ 2 * Real.sin α - 6 * z₁ * Real.sin (2 * α) + 4 * Real.sin (3 * α)) :
          ℝ) : ℂ) *
        (((z₁ - 2 : ℝ) : ℂ) ^ 3 - z₂ ^ 3) * (((z₁ - 2 : ℝ) : ℂ) ^ 3 - z₂' ^ 3) *
        ((z₁ : ℂ) ^ 3 - z₂ ^ 3) * ((z₁ : ℂ) ^ 3 - z₂' ^ 3) := by
  intro z₂ z₂'
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3_gt1 : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hz₁_lt2 : z₁ < 2 := by
    have : 2 / Real.sqrt 3 < 2 := div_lt_self (by norm_num) h3_gt1
    linarith
  have hfac := discProd_dihedralOrbital (by norm_num : 1 ≤ 2) (z₁ - 2) z₁ ![z₂]
  simp only [Nat.reduceSub, Fin.prod_univ_one, Fin.isValue, Matrix.cons_val_zero,
    Fin.not_lt_zero, Finset.filter_false, Finset.prod_empty, mul_one] at hfac
  set R : ℝ := (3 : ℝ) ^ 2 * |z₁ - 2| * |z₁| * |(z₁ - 2) ^ 3 - z₁ ^ 3| *
    (‖z₂‖ ^ 2 * ‖((z₁ - 2 : ℝ) : ℂ) ^ 3 - z₂ ^ 3‖ ^ 2 * ‖(z₁ : ℂ) ^ 3 - z₂ ^ 3‖ ^ 2 *
      ‖z₂ ^ 3 - starRingEnd ℂ z₂ ^ 3‖)
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  have hpow6 : discProd (dihedralOrbital (m := 2) (z₁ - 2) z₁ ![z₂]) ^ ((1 : ℝ) / 6) = R := by
    rw [hfac, ← Real.rpow_natCast R 6, ← Real.rpow_mul hR_nn]
    norm_num
  have hdiv9 : discProd (dihedralOrbital (m := 2) (z₁ - 2) z₁ ![z₂]) ^ ((1 : ℝ) / 6) / 9 =
      |z₁ - 2| * |z₁| * |(z₁ - 2) ^ 3 - z₁ ^ 3| *
        (‖z₂‖ ^ 2 * ‖((z₁ - 2 : ℝ) : ℂ) ^ 3 - z₂ ^ 3‖ ^ 2 * ‖(z₁ : ℂ) ^ 3 - z₂ ^ 3‖ ^ 2 *
          ‖z₂ ^ 3 - starRingEnd ℂ z₂ ^ 3‖) := by
    rw [hpow6]; dsimp [R]; norm_num; ring
  have h0_abs : |z₁ - 2| = 2 - z₁ := by rw [abs_of_neg (by linarith)]; ring
  have h1_abs : |z₁| = z₁ := abs_of_pos hz₁_pos
  have h01_abs : |(z₁ - 2) ^ 3 - z₁ ^ 3| = 6 * z₁ ^ 2 - 12 * z₁ + 8 := by
    have hpos : 0 < z₁ ^ 3 - (z₁ - 2) ^ 3 := by
      have : z₁ ^ 3 - (z₁ - 2) ^ 3 = 6 * (z₁ - 1) ^ 2 + 2 := by ring
      linarith [sq_nonneg (z₁ - 1)]
    rw [abs_sub_comm, abs_of_pos hpos]; ring
  have hz₂_norm_sq : ‖z₂‖ ^ 2 = z₁ ^ 2 - 4 * z₁ * Real.cos α + 4 := by
    rw [norm_sq_complex, show z₂ = (z₁ : ℂ) - 2 * Complex.exp ((α : ℂ) * Complex.I) from rfl,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.add_re, Complex.I_re, mul_zero, sub_zero, Complex.sub_im,
      Complex.ofReal_im, Complex.mul_im, Complex.add_im, Complex.I_im, mul_one, add_zero,
      zero_sub, zero_mul]
    nlinarith [Real.sin_sq_add_cos_sq α]
  have hz₂_conj : starRingEnd ℂ z₂ = z₂' := by
    dsimp [z₂, z₂']
    simp only [map_sub, Complex.conj_ofReal, map_mul, map_ofNat, ← Complex.exp_conj,
      Complex.conj_I]
    congr 2; ring
  have hpair_norm_sq : ∀ a : ℝ, (‖((a : ℂ) - z₂ ^ 3)‖ : ℂ) ^ 2 =
      ((a : ℂ) - z₂ ^ 3) * ((a : ℂ) - z₂' ^ 3) := fun a ↦ by
    have h1 : (‖((a : ℂ) - z₂ ^ 3)‖ : ℂ) ^ 2 =
        ((Complex.normSq ((a : ℂ) - z₂ ^ 3) : ℝ) : ℂ) := by
      rw [Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hconj : starRingEnd ℂ ((a : ℂ) - z₂ ^ 3) = (a : ℂ) - z₂' ^ 3 := by
      simp only [map_sub, Complex.conj_ofReal, map_pow, hz₂_conj]
    rw [h1, ← Complex.mul_conj, hconj]
  have him_cubed : (‖z₂ ^ 3 - starRingEnd ℂ z₂ ^ 3‖ : ℂ) =
      ((4 * (3 * z₁ ^ 2 * Real.sin α - 6 * z₁ * Real.sin (2 * α) + 4 * Real.sin (3 * α)) :
        ℝ) : ℂ) := by
    have him := (dodecagon_z2_cubed_im_nonpos hα_pos hα_le hz₁_le).2
    rw [← map_pow, ← him]
    have hsin_eq : ∀ t : ℝ, Complex.I * (Complex.exp ((t : ℂ) * Complex.I) -
        Complex.exp ((-(t : ℂ)) * Complex.I)) = (-2 * (Real.sin t : ℂ)) := fun t ↦ by
      rw [show (-(t : ℂ)) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      simp only [Complex.ofReal_neg]
      linear_combination (2 * (Real.sin t : ℂ)) * Complex.I_sq
    have hpow_sub : z₂ ^ 3 - z₂' ^ 3 =
        -6 * (z₁ : ℂ) ^ 2 * (Complex.exp ((α : ℂ) * Complex.I) -
            Complex.exp ((-(α : ℂ)) * Complex.I)) +
          12 * (z₁ : ℂ) * (Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) -
            Complex.exp ((-((2 * α : ℝ) : ℂ)) * Complex.I)) -
          8 * (Complex.exp (((3 * α : ℝ) : ℂ) * Complex.I) -
            Complex.exp ((-((3 * α : ℝ) : ℂ)) * Complex.I)) := by
      have he2 : Complex.exp ((α : ℂ) * Complex.I) ^ 2 =
          Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have he3 : Complex.exp ((α : ℂ) * Complex.I) ^ 3 =
          Complex.exp (((3 * α : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have he2' : Complex.exp ((-(α : ℂ)) * Complex.I) ^ 2 =
          Complex.exp ((-((2 * α : ℝ) : ℂ)) * Complex.I) := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have he3' : Complex.exp ((-(α : ℂ)) * Complex.I) ^ 3 =
          Complex.exp ((-((3 * α : ℝ) : ℂ)) * Complex.I) := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      dsimp [z₂, z₂']
      linear_combination 12 * (z₁ : ℂ) * (he2 - he2') - 8 * (he3 - he3')
    have hmul_I : Complex.I * (z₂ ^ 3 - z₂' ^ 3) =
        -6 * (z₁ : ℂ) ^ 2 * (Complex.I * (Complex.exp ((α : ℂ) * Complex.I) -
            Complex.exp ((-(α : ℂ)) * Complex.I))) +
          12 * (z₁ : ℂ) * (Complex.I * (Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) -
            Complex.exp ((-((2 * α : ℝ) : ℂ)) * Complex.I))) -
          8 * (Complex.I * (Complex.exp (((3 * α : ℝ) : ℂ) * Complex.I) -
            Complex.exp ((-((3 * α : ℝ) : ℂ)) * Complex.I))) := by
      rw [hpow_sub]; ring
    rw [map_pow, hz₂_conj, hmul_I, hsin_eq α, hsin_eq (2 * α), hsin_eq (3 * α)]
    push_cast; ring
  have hpair0 : (‖(((z₁ - 2 : ℝ) : ℂ) ^ 3 - z₂ ^ 3)‖ : ℂ) ^ 2 =
      (((z₁ - 2 : ℝ) : ℂ) ^ 3 - z₂ ^ 3) * (((z₁ - 2 : ℝ) : ℂ) ^ 3 - z₂' ^ 3) := by
    have h := hpair_norm_sq ((z₁ - 2) ^ 3)
    rwa [show (((z₁ - 2) ^ 3 : ℝ) : ℂ) = ((z₁ - 2 : ℝ) : ℂ) ^ 3 by push_cast; ring] at h
  have hpair1 : (‖(z₁ : ℂ) ^ 3 - z₂ ^ 3‖ : ℂ) ^ 2 =
      ((z₁ : ℂ) ^ 3 - z₂ ^ 3) * ((z₁ : ℂ) ^ 3 - z₂' ^ 3) := by
    have h := hpair_norm_sq (z₁ ^ 3)
    rwa [show ((z₁ ^ 3 : ℝ) : ℂ) = (z₁ : ℂ) ^ 3 by push_cast; ring] at h
  rw [h0_abs, h1_abs, h01_abs, hz₂_norm_sq] at hdiv9
  have hdiv9c := congr_arg (fun r : ℝ ↦ (r : ℂ)) hdiv9
  simp only [Complex.ofReal_mul, Complex.ofReal_pow] at hdiv9c
  rw [hpair0, hpair1, him_cubed] at hdiv9c
  rw [hdiv9c]; ring

end Papers.arxiv_2603_07088
