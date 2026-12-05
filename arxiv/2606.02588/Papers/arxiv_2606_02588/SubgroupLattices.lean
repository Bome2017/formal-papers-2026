module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seewoo Lee, Byung-Hak Hwang, Hyojae Lim,
   Jihoon Hyun, Ilkyoo Choi, Yeachan Park, Jineon Baek, Hyukpyo Hong, Keewoo Lee, Jaeseong Heo,
   Hyungryul Baik, Chul-hee Lee, Kyu-Hwan Lee, "Lean-GAP: A Dataset of Formalized Graduate
   Algebra Problems", arXiv:2606.02588, https://arxiv.org/abs/2606.02588. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2606_02588.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Subgroup Lattices of the Modular and Quasidihedral Groups of Order 16

Formal proofs of Dummit–Foote Exercises 2.5.14 (`DF_2_5_14_4`) and 2.5.11 (`DF_2_5_11_1`,
`DF_2_5_11_2`) from Appendix A.4 and Figure 2 of Lee et al., *"Lean-GAP: A Dataset of Formalized
Graduate Algebra Problems"* (`arXiv:2606.02588`).

## Main results

- `card_M`: The presented modular group `M` has cardinality 16.
- `df_2_5_14_4`: Order isomorphism between `Subgroup M` and `AddSubgroup (ZMod 2 × ZMod 8)`
  (Appendix A.4, `main.tex:1113-1114`).
- `card_QD`: The presented quasidihedral group `QD` has cardinality 16.
- `df_2_5_11_1`: Each generating set in `df2511Ans` is finite of cardinality `≤ 2`
  (Appendix A.4, `main.tex:1218`).
- `df_2_5_11_2`: All 16 subgroup-lattice relations and distinctness `A₂ ≠ A₃` for Figure 2
  (Appendix A.4, `main.tex:1221-1237`).
- `df_2_5_11_complete_lattice`: Every subgroup of `QD` is one of the 15 vertices of Figure 2, and
  all 15 vertices are pairwise distinct.
-/

namespace Papers.arxiv_2606_02588

public section

/-! ### Concrete model and subgroup lattice of the modular group `M` -/

/-- Concrete semidirect product model `ℤ / 2ℤ ⋉ ℤ / 8ℤ` for the modular group `M` of order 16,
with `(b, a)` representing `v ^ a * u ^ b`. -/
@[ext]
private structure ConcreteM where
  b : ZMod 2
  a : ZMod 8
  deriving DecidableEq

private def concreteMEquivProd : ConcreteM ≃ ZMod 2 × ZMod 8 where
  toFun x := (x.b, x.a)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFintypeConcreteM : Fintype ConcreteM :=
  Fintype.ofEquiv (ZMod 2 × ZMod 8) concreteMEquivProd.symm

private def concreteMMul (x y : ConcreteM) : ConcreteM :=
  ⟨x.b + y.b, x.a + (if x.b = 0 then y.a else 5 * y.a)⟩

private def concreteMInv (x : ConcreteM) : ConcreteM :=
  ⟨x.b, if x.b = 0 then -x.a else -(5 * x.a)⟩

private lemma zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma concreteMMul_assoc (x y z : ConcreteM) :
    concreteMMul (concreteMMul x y) z = concreteMMul x (concreteMMul y z) := by
  rcases x with ⟨bx, ax⟩
  rcases y with ⟨by_, ay⟩
  rcases z with ⟨bz, az⟩
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h25 : (25 : ZMod 8) = 1 := by decide
  rcases zmod2_cases bx with rfl | rfl <;>
    rcases zmod2_cases by_ with rfl | rfl <;>
    rcases zmod2_cases bz with rfl | rfl <;>
    apply ConcreteM.ext <;>
    simp only [concreteMMul, zero_add, add_zero, h10, h11, ↓reduceIte]
  all_goals first
    | (ring; done)
    | (have h : ax + 5 * (ay + 5 * az) = ax + 5 * ay + 25 * az := by ring
       rw [h, h25, one_mul])

private lemma concreteMMul_one_left (x : ConcreteM) : concreteMMul ⟨0, 0⟩ x = x := by
  rcases x with ⟨bx, ax⟩
  apply ConcreteM.ext <;> simp only [concreteMMul, zero_add, ↓reduceIte]

private lemma concreteMMul_one_right (x : ConcreteM) : concreteMMul x ⟨0, 0⟩ = x := by
  rcases x with ⟨bx, ax⟩
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases bx with rfl | rfl <;>
    apply ConcreteM.ext <;>
    simp only [concreteMMul, add_zero, mul_zero, h10, ↓reduceIte]

private lemma concreteMInv_mul (x : ConcreteM) : concreteMMul (concreteMInv x) x = ⟨0, 0⟩ := by
  rcases x with ⟨bx, ax⟩
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases bx with rfl | rfl <;>
    apply ConcreteM.ext <;>
    simp only [concreteMMul, concreteMInv, zero_add, neg_add_cancel, h10, h11, ↓reduceIte]

private instance instGroupConcreteM : Group ConcreteM where
  one := ⟨0, 0⟩
  mul := concreteMMul
  inv := concreteMInv
  mul_assoc := concreteMMul_assoc
  one_mul := concreteMMul_one_left
  mul_one := concreteMMul_one_right
  inv_mul_cancel := concreteMInv_mul

private lemma m_u_mul_v_pow (k : ℕ) : M.u * M.v ^ k = M.v ^ (5 * k) * M.u := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      M.u * M.v ^ (k + 1) = (M.u * M.v ^ k) * M.v := by rw [pow_succ, mul_assoc]
      _ = M.v ^ (5 * k) * (M.u * M.v) := by rw [ih, mul_assoc]
      _ = M.v ^ (5 * k) * (M.v ^ 5 * M.u) := by rw [M.u_mul_v]
      _ = M.v ^ (5 * (k + 1)) * M.u := by rw [← mul_assoc, ← pow_add]; congr 2

private lemma m_v_pow_mod (k : ℕ) : M.v ^ (k % 8) = M.v ^ k := by
  have hdiv : k = 8 * (k / 8) + k % 8 := (Nat.div_add_mod k 8).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, M.v_pow_eight, one_pow, one_mul]

private lemma m_u_pow_mod (k : ℕ) : M.u ^ (k % 2) = M.u ^ k := by
  have hdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, M.u_pow_two, one_pow, one_mul]

private def mToConcrete : M →* ConcreteM :=
  M.toGroup ⟨1, 0⟩ ⟨0, 1⟩ (by decide) (by decide) (by decide)

private def concreteToM : ConcreteM →* M where
  toFun x := M.v ^ x.a.val * M.u ^ x.b.val
  map_one' := by
    change M.v ^ (0 : ZMod 8).val * M.u ^ (0 : ZMod 2).val = 1
    simp
  map_mul' x y := by
    rcases x with ⟨bx, ax⟩
    rcases y with ⟨by_, ay⟩
    fin_cases bx
    · change M.v ^ (ax + ay).val * M.u ^ (0 + by_).val =
        M.v ^ ax.val * M.u ^ (0 : ZMod 2).val * (M.v ^ ay.val * M.u ^ by_.val)
      simp only [zero_add, ZMod.val_zero, pow_zero, mul_one, ZMod.val_add, m_v_pow_mod, pow_add,
        mul_assoc]
    · change M.v ^ (ax + 5 * ay).val * M.u ^ (1 + by_).val =
        M.v ^ ax.val * M.u ^ (1 : ZMod 2).val * (M.v ^ ay.val * M.u ^ by_.val)
      have hval_a : (ax + 5 * ay).val = (ax.val + 5 * ay.val) % 8 := by
        rw [ZMod.val_add, ZMod.val_mul]
        have h5 : (5 : ZMod 8).val = 5 := rfl
        rw [h5, Nat.add_mod_mod]
      have hval_b : (1 + by_).val = (1 + by_.val) % 2 := by
        rw [ZMod.val_add]
        rfl
      rw [hval_a, hval_b, m_v_pow_mod, m_u_pow_mod, pow_add, pow_add]
      have h1 : (1 : ZMod 2).val = 1 := rfl
      rw [h1, pow_one]
      calc
        M.v ^ ax.val * M.v ^ (5 * ay.val) * (M.u * M.u ^ by_.val) =
            M.v ^ ax.val * (M.v ^ (5 * ay.val) * M.u) * M.u ^ by_.val := by simp [mul_assoc]
        _ = M.v ^ ax.val * (M.u * M.v ^ ay.val) * M.u ^ by_.val := by rw [m_u_mul_v_pow]
        _ = M.v ^ ax.val * M.u * (M.v ^ ay.val * M.u ^ by_.val) := by simp [mul_assoc]

private def mEquivConcrete : M ≃* ConcreteM where
  toFun := mToConcrete
  invFun := concreteToM
  left_inv x := by
    have hcomp : concreteToM.comp mToConcrete = MonoidHom.id M := by
      apply M.hom_ext
      · change concreteToM (mToConcrete M.u) = M.u
        simp only [mToConcrete, M.toGroup_u, concreteToM, MonoidHom.coe_mk, OneHom.coe_mk,
          ZMod.val_zero, pow_zero, one_mul]
        have h1 : (1 : ZMod 2).val = 1 := rfl
        rw [h1, pow_one]
      · change concreteToM (mToConcrete M.v) = M.v
        simp only [mToConcrete, M.toGroup_v, concreteToM, MonoidHom.coe_mk, OneHom.coe_mk,
          ZMod.val_zero, pow_zero, mul_one]
        have h1 : (1 : ZMod 8).val = 1 := rfl
        rw [h1, pow_one]
    exact DFunLike.congr_fun hcomp x
  right_inv x := by
    rcases x with ⟨b, a⟩
    have hmul : mToConcrete (concreteToM ⟨b, a⟩) =
        (⟨0, 1⟩ : ConcreteM) ^ a.val * (⟨1, 0⟩ : ConcreteM) ^ b.val := by
      simp only [concreteToM, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_pow, mToConcrete,
        M.toGroup_v, M.toGroup_u]
    rw [hmul]
    fin_cases b <;> fin_cases a <;> decide
  map_mul' := map_mul mToConcrete

/-- The presented modular group `M` has order 16. -/
theorem card_M : Nat.card M = 16 := by
  rw [Nat.card_congr mEquivConcrete.toEquiv, Nat.card_eq_fintype_card]
  decide

private lemma concreteM_b_cases (x : ConcreteM) : x.b = 0 ∨ x.b = 1 := by
  rcases x with ⟨bx, _⟩
  fin_cases bx
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma concreteM_mul_eq_add_of_b_eq_zero {x y : ConcreteM} (hx : x.b = 0) :
    concreteMEquivProd (x * y) = concreteMEquivProd x + concreteMEquivProd y := by
  rcases x with ⟨bx, ax⟩
  rcases y with ⟨by_, ay⟩
  subst hx
  ext <;> dsimp only [concreteMEquivProd, Equiv.coe_fn_mk, Prod.fst_add, Prod.snd_add]
  · change (0 : ZMod 2) + by_ = 0 + by_; rfl
  · change ax + (if (0 : ZMod 2) = 0 then ay else 5 * ay) = ax + ay; simp

private lemma concreteM_mul_pow_four_eq_add_of_b_eq_one {x y : ConcreteM} (hx : x.b = 1) :
    concreteMEquivProd (x * y * y ^ 4) = concreteMEquivProd x + concreteMEquivProd y := by
  rcases x with ⟨bx, ax⟩
  rcases y with ⟨by_, ay⟩
  subst hx
  fin_cases by_ <;> fin_cases ax <;> fin_cases ay <;> decide

private lemma concreteM_inv_eq_neg_of_b_eq_zero {x : ConcreteM} (hx : x.b = 0) :
    concreteMEquivProd x⁻¹ = -concreteMEquivProd x := by
  rcases x with ⟨bx, ax⟩
  subst hx
  fin_cases ax <;> decide

private lemma concreteM_inv_mul_pow_four_eq_neg_of_b_eq_one {x : ConcreteM} (hx : x.b = 1) :
    concreteMEquivProd (x⁻¹ * x ^ 4) = -concreteMEquivProd x := by
  rcases x with ⟨bx, ax⟩
  subst hx
  fin_cases ax <;> decide

private lemma concreteM_mul_eq_add_four_smul_of_b_eq_one {x y : ConcreteM} (hx : x.b = 1) :
    concreteMEquivProd (x * y) =
      concreteMEquivProd x + concreteMEquivProd y + 4 • concreteMEquivProd y := by
  rcases x with ⟨bx, ax⟩
  rcases y with ⟨by_, ay⟩
  subst hx
  fin_cases by_ <;> fin_cases ax <;> fin_cases ay <;> decide

private lemma concreteM_inv_eq_neg_add_four_smul_of_b_eq_one {x : ConcreteM} (hx : x.b = 1) :
    concreteMEquivProd x⁻¹ = -concreteMEquivProd x + 4 • concreteMEquivProd x := by
  rcases x with ⟨bx, ax⟩
  subst hx
  fin_cases ax <;> decide

/-- Order isomorphism between `Subgroup ConcreteM` and `AddSubgroup (ZMod 2 × ZMod 8)` given by
preserving the exact underlying subset under `concreteMEquivProd`. -/
private def subgroupConcreteMOrderIso : Subgroup ConcreteM ≃o AddSubgroup (ZMod 2 × ZMod 8) where
  toFun H :=
    { carrier := concreteMEquivProd '' (H : Set ConcreteM)
      zero_mem' := ⟨1, H.one_mem, rfl⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        rcases concreteM_b_cases x with h0 | h1
        · exact ⟨x * y, H.mul_mem hx hy, concreteM_mul_eq_add_of_b_eq_zero h0⟩
        · exact ⟨x * y * y ^ 4, H.mul_mem (H.mul_mem hx hy) (H.pow_mem hy 4),
            concreteM_mul_pow_four_eq_add_of_b_eq_one h1⟩
      neg_mem' := by
        rintro _ ⟨x, hx, rfl⟩
        rcases concreteM_b_cases x with h0 | h1
        · exact ⟨x⁻¹, H.inv_mem hx, concreteM_inv_eq_neg_of_b_eq_zero h0⟩
        · exact ⟨x⁻¹ * x ^ 4, H.mul_mem (H.inv_mem hx) (H.pow_mem hx 4),
            concreteM_inv_mul_pow_four_eq_neg_of_b_eq_one h1⟩ }
  invFun K :=
    { carrier := concreteMEquivProd ⁻¹' (K : Set (ZMod 2 × ZMod 8))
      one_mem' := K.zero_mem
      mul_mem' := by
        intro x y hx hy
        change concreteMEquivProd (x * y) ∈ K
        rcases concreteM_b_cases x with h0 | h1
        · rw [concreteM_mul_eq_add_of_b_eq_zero h0]
          exact K.add_mem hx hy
        · rw [concreteM_mul_eq_add_four_smul_of_b_eq_one h1]
          exact K.add_mem (K.add_mem hx hy) (K.nsmul_mem hy 4)
      inv_mem' := by
        intro x hx
        change concreteMEquivProd x⁻¹ ∈ K
        rcases concreteM_b_cases x with h0 | h1
        · rw [concreteM_inv_eq_neg_of_b_eq_zero h0]
          exact K.neg_mem hx
        · rw [concreteM_inv_eq_neg_add_four_smul_of_b_eq_one h1]
          exact K.add_mem (K.neg_mem hx) (K.nsmul_mem hx 4) }
  left_inv H := by
    ext x
    change concreteMEquivProd x ∈ concreteMEquivProd '' (H : Set ConcreteM) ↔ x ∈ H
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact concreteMEquivProd.injective hxy ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  right_inv K := by
    ext p
    change p ∈ concreteMEquivProd '' (concreteMEquivProd ⁻¹' (K : Set (ZMod 2 × ZMod 8))) ↔ p ∈ K
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hp
      exact ⟨concreteMEquivProd.symm p, by simpa using hp, concreteMEquivProd.apply_symm_apply p⟩
  map_rel_iff' := by
    intro H₁ H₂
    constructor
    · intro h x hx
      have hmem : concreteMEquivProd x ∈ concreteMEquivProd '' (H₂ : Set ConcreteM) :=
        h ⟨x, hx, rfl⟩
      rcases hmem with ⟨y, hy, hxy⟩
      exact concreteMEquivProd.injective hxy ▸ hy
    · intro h p hp
      rcases hp with ⟨x, hx, rfl⟩
      exact ⟨x, h hx, rfl⟩

/-- Order isomorphism on subgroup lattices induced by a group isomorphism. -/
private def subgroupOrderIsoOfMulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    Subgroup G₁ ≃o Subgroup G₂ where
  toFun H := H.map e.toMonoidHom
  invFun K := K.comap e.toMonoidHom
  left_inv H := by
    ext x
    simp
  right_inv K := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩
  map_rel_iff' := by
    intro H₁ H₂
    constructor
    · intro h x hx
      have hmem : e x ∈ H₂.map e.toMonoidHom := h ⟨x, hx, rfl⟩
      rcases hmem with ⟨y, hy, hxy⟩
      exact e.injective hxy ▸ hy
    · intro h y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨x, h hx, rfl⟩

/-- Dummit–Foote Exercise 2.5.14 (`DF_2_5_14_4`, Appendix A.4, `main.tex:1113-1114`): the subgroup
lattice of the modular group `M` of order 16 is order-isomorphic to the subgroup lattice of
`ℤ / 2ℤ × ℤ / 8ℤ`. -/
theorem df_2_5_14_4 : Nonempty (Subgroup M ≃o AddSubgroup (ZMod 2 × ZMod 8)) :=
  ⟨(subgroupOrderIsoOfMulEquiv mEquivConcrete).trans subgroupConcreteMOrderIso⟩

/-! ### Concrete model and subgroup lattice of the quasidihedral group `QD` -/

/-- Concrete semidirect product model `ℤ / 8ℤ ⋊ ℤ / 2ℤ` for the quasidihedral group `QD` of
order 16, with `(a, b)` representing `σ ^ a * τ ^ b` and `τ * σ = σ ^ 3 * τ`. -/
@[ext]
private structure ConcreteQD where
  a : ZMod 8
  b : ZMod 2
  deriving DecidableEq

private def concreteQDEquivProd : ConcreteQD ≃ ZMod 8 × ZMod 2 where
  toFun x := (x.a, x.b)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFintypeConcreteQD : Fintype ConcreteQD :=
  Fintype.ofEquiv (ZMod 8 × ZMod 2) concreteQDEquivProd.symm

private def concreteQDMul (x y : ConcreteQD) : ConcreteQD :=
  ⟨x.a + (if x.b = 0 then y.a else 3 * y.a), x.b + y.b⟩

private def concreteQDInv (x : ConcreteQD) : ConcreteQD :=
  ⟨if x.b = 0 then -x.a else -(3 * x.a), x.b⟩

private lemma concreteQDMul_assoc (x y z : ConcreteQD) :
    concreteQDMul (concreteQDMul x y) z = concreteQDMul x (concreteQDMul y z) := by
  rcases x with ⟨ax, bx⟩
  rcases y with ⟨ay, by_⟩
  rcases z with ⟨az, bz⟩
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h9 : (9 : ZMod 8) = 1 := by decide
  rcases zmod2_cases bx with rfl | rfl <;>
    rcases zmod2_cases by_ with rfl | rfl <;>
    rcases zmod2_cases bz with rfl | rfl <;>
    apply ConcreteQD.ext <;>
    simp only [concreteQDMul, zero_add, add_zero, h10, h11, ↓reduceIte]
  all_goals first
    | (ring; done)
    | (have h : ax + 3 * (ay + 3 * az) = ax + 3 * ay + 9 * az := by ring
       rw [h, h9, one_mul])

private lemma concreteQDMul_one_left (x : ConcreteQD) : concreteQDMul ⟨0, 0⟩ x = x := by
  rcases x with ⟨ax, bx⟩
  apply ConcreteQD.ext <;> simp only [concreteQDMul, zero_add, ↓reduceIte]

private lemma concreteQDMul_one_right (x : ConcreteQD) : concreteQDMul x ⟨0, 0⟩ = x := by
  rcases x with ⟨ax, bx⟩
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases bx with rfl | rfl <;>
    apply ConcreteQD.ext <;>
    simp only [concreteQDMul, add_zero, mul_zero, h10, ↓reduceIte]

private lemma concreteQDInv_mul (x : ConcreteQD) : concreteQDMul (concreteQDInv x) x = ⟨0, 0⟩ := by
  rcases x with ⟨ax, bx⟩
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases bx with rfl | rfl <;>
    apply ConcreteQD.ext <;>
    simp only [concreteQDMul, concreteQDInv, zero_add, neg_add_cancel, h10, h11, ↓reduceIte]

private instance instGroupConcreteQD : Group ConcreteQD where
  one := ⟨0, 0⟩
  mul := concreteQDMul
  inv := concreteQDInv
  mul_assoc := concreteQDMul_assoc
  one_mul := concreteQDMul_one_left
  mul_one := concreteQDMul_one_right
  inv_mul_cancel := concreteQDInv_mul

private lemma qd_tau_mul_sigma_pow (k : ℕ) : QD.τ * QD.σ ^ k = QD.σ ^ (3 * k) * QD.τ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      QD.τ * QD.σ ^ (k + 1) = (QD.τ * QD.σ ^ k) * QD.σ := by rw [pow_succ, mul_assoc]
      _ = QD.σ ^ (3 * k) * (QD.τ * QD.σ) := by rw [ih, mul_assoc]
      _ = QD.σ ^ (3 * k) * (QD.σ ^ 3 * QD.τ) := by rw [QD.tau_mul_sigma]
      _ = QD.σ ^ (3 * (k + 1)) * QD.τ := by rw [← mul_assoc, ← pow_add]; congr 2

private lemma qd_sigma_pow_mod (k : ℕ) : QD.σ ^ (k % 8) = QD.σ ^ k := by
  have hdiv : k = 8 * (k / 8) + k % 8 := (Nat.div_add_mod k 8).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, QD.sigma_pow_eight, one_pow, one_mul]

private lemma qd_tau_pow_mod (k : ℕ) : QD.τ ^ (k % 2) = QD.τ ^ k := by
  have hdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, QD.tau_pow_two, one_pow, one_mul]

private def qdToConcrete : QD →* ConcreteQD :=
  QD.toGroup ⟨1, 0⟩ ⟨0, 1⟩ (by decide) (by decide) (by decide)

private def concreteToQD : ConcreteQD →* QD where
  toFun x := QD.σ ^ x.a.val * QD.τ ^ x.b.val
  map_one' := by
    change QD.σ ^ (0 : ZMod 8).val * QD.τ ^ (0 : ZMod 2).val = 1
    simp
  map_mul' x y := by
    rcases x with ⟨ax, bx⟩
    rcases y with ⟨ay, by_⟩
    fin_cases bx
    · change QD.σ ^ (ax + ay).val * QD.τ ^ (0 + by_).val =
        QD.σ ^ ax.val * QD.τ ^ (0 : ZMod 2).val * (QD.σ ^ ay.val * QD.τ ^ by_.val)
      simp only [zero_add, ZMod.val_zero, pow_zero, mul_one, ZMod.val_add, qd_sigma_pow_mod,
        pow_add, mul_assoc]
    · change QD.σ ^ (ax + 3 * ay).val * QD.τ ^ (1 + by_).val =
        QD.σ ^ ax.val * QD.τ ^ (1 : ZMod 2).val * (QD.σ ^ ay.val * QD.τ ^ by_.val)
      have hval_a : (ax + 3 * ay).val = (ax.val + 3 * ay.val) % 8 := by
        rw [ZMod.val_add, ZMod.val_mul]
        have h3 : (3 : ZMod 8).val = 3 := rfl
        rw [h3, Nat.add_mod_mod]
      have hval_b : (1 + by_).val = (1 + by_.val) % 2 := by
        rw [ZMod.val_add]
        rfl
      rw [hval_a, hval_b, qd_sigma_pow_mod, qd_tau_pow_mod, pow_add, pow_add]
      have h1 : (1 : ZMod 2).val = 1 := rfl
      rw [h1, pow_one]
      calc
        QD.σ ^ ax.val * QD.σ ^ (3 * ay.val) * (QD.τ * QD.τ ^ by_.val) =
            QD.σ ^ ax.val * (QD.σ ^ (3 * ay.val) * QD.τ) * QD.τ ^ by_.val := by simp [mul_assoc]
        _ = QD.σ ^ ax.val * (QD.τ * QD.σ ^ ay.val) * QD.τ ^ by_.val := by
          rw [qd_tau_mul_sigma_pow]
        _ = QD.σ ^ ax.val * QD.τ * (QD.σ ^ ay.val * QD.τ ^ by_.val) := by simp [mul_assoc]

private def qdEquivConcrete : QD ≃* ConcreteQD where
  toFun := qdToConcrete
  invFun := concreteToQD
  left_inv x := by
    have hcomp : concreteToQD.comp qdToConcrete = MonoidHom.id QD := by
      apply QD.hom_ext
      · change concreteToQD (qdToConcrete QD.σ) = QD.σ
        simp only [qdToConcrete, QD.toGroup_sigma, concreteToQD, MonoidHom.coe_mk, OneHom.coe_mk,
          ZMod.val_zero, pow_zero, mul_one]
        have h1 : (1 : ZMod 8).val = 1 := rfl
        rw [h1, pow_one]
      · change concreteToQD (qdToConcrete QD.τ) = QD.τ
        simp only [qdToConcrete, QD.toGroup_tau, concreteToQD, MonoidHom.coe_mk, OneHom.coe_mk,
          ZMod.val_zero, pow_zero, one_mul]
        have h1 : (1 : ZMod 2).val = 1 := rfl
        rw [h1, pow_one]
    exact DFunLike.congr_fun hcomp x
  right_inv x := by
    rcases x with ⟨a, b⟩
    have hmul : qdToConcrete (concreteToQD ⟨a, b⟩) =
        (⟨1, 0⟩ : ConcreteQD) ^ a.val * (⟨0, 1⟩ : ConcreteQD) ^ b.val := by
      simp only [concreteToQD, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_pow, qdToConcrete,
        QD.toGroup_sigma, QD.toGroup_tau]
    rw [hmul]
    fin_cases a <;> fin_cases b <;> decide
  map_mul' := map_mul qdToConcrete

/-- The presented quasidihedral group `QD` has order 16. -/
theorem card_QD : Nat.card QD = 16 := by
  rw [Nat.card_congr qdEquivConcrete.toEquiv, Nat.card_eq_fintype_card]
  decide

private lemma concreteQD_mul_a (x y : ConcreteQD) :
    (x * y).a = x.a + (if x.b = 0 then y.a else 3 * y.a) := rfl

private lemma concreteQD_mul_b (x y : ConcreteQD) : (x * y).b = x.b + y.b := rfl

private lemma zmod8_cases (a : ZMod 8) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

private lemma concreteQD_pow_sigma (k : ℕ) :
    (⟨1, 0⟩ : ConcreteQD) ^ k = ⟨(k : ZMod 8), 0⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih]
    apply ConcreteQD.ext
    · rw [concreteQD_mul_a]; simp
    · rw [concreteQD_mul_b]; simp

/-- Helper: construct a `Subgroup ConcreteQD` from a finite closed set `s : Finset ConcreteQD`. -/
private def mkConcreteQDSubgroup (s : Finset ConcreteQD) (h1 : (1 : ConcreteQD) ∈ s)
    (hmul : ∀ x ∈ s, ∀ y ∈ s, x * y ∈ s) (hinv : ∀ x ∈ s, x⁻¹ ∈ s) : Subgroup ConcreteQD where
  carrier := (s : Set ConcreteQD)
  one_mem' := h1
  mul_mem' := fun hx hy ↦ hmul _ hx _ hy
  inv_mem' := fun hx ↦ hinv _ hx

private lemma subgroup_map_closure_eq_mk {S : Set QD} {s : Finset ConcreteQD}
    (h1 : (1 : ConcreteQD) ∈ s) (hmul : ∀ x ∈ s, ∀ y ∈ s, x * y ∈ s)
    (hinv : ∀ x ∈ s, x⁻¹ ∈ s)
    (hle : ∀ g ∈ S, qdEquivConcrete g ∈ s)
    (hge : ∀ x ∈ s, x ∈ Subgroup.closure (qdEquivConcrete '' S)) :
    (Subgroup.closure S).map qdEquivConcrete.toMonoidHom =
      mkConcreteQDSubgroup s h1 hmul hinv := by
  rw [MonoidHom.map_closure]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨g, hg, rfl⟩
    exact hle g hg
  · intro x hx
    exact hge x hx

private def sG0 : Finset ConcreteQD :=
  {⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨4, 0⟩, ⟨4, 1⟩, ⟨6, 0⟩, ⟨6, 1⟩}

private def sG1 : Finset ConcreteQD :=
  {⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨7, 0⟩}

private def sG2 : Finset ConcreteQD :=
  {⟨0, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨3, 1⟩, ⟨4, 0⟩, ⟨5, 1⟩, ⟨6, 0⟩, ⟨7, 1⟩}

private def sH0 : Finset ConcreteQD := {⟨0, 0⟩, ⟨0, 1⟩, ⟨4, 0⟩, ⟨4, 1⟩}
private def sH1 : Finset ConcreteQD := {⟨0, 0⟩, ⟨6, 1⟩}
private def sH2 : Finset ConcreteQD := {⟨0, 0⟩, ⟨0, 1⟩}
private def sH3 : Finset ConcreteQD := {⟨0, 0⟩, ⟨4, 0⟩}

private def sA0 : Finset ConcreteQD := {⟨0, 0⟩, ⟨2, 1⟩, ⟨4, 0⟩, ⟨6, 1⟩}
private def sA1 : Finset ConcreteQD := {⟨0, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩}
private def sA2 : Finset ConcreteQD := {⟨0, 0⟩, ⟨1, 1⟩, ⟨4, 0⟩, ⟨5, 1⟩}
private def sA3 : Finset ConcreteQD := {⟨0, 0⟩, ⟨3, 1⟩, ⟨4, 0⟩, ⟨7, 1⟩}
private def sA4 : Finset ConcreteQD := {⟨0, 0⟩, ⟨2, 1⟩}
private def sA5 : Finset ConcreteQD := {⟨0, 0⟩, ⟨4, 1⟩}

private lemma qdEquiv_sigma : qdEquivConcrete QD.σ = ⟨1, 0⟩ := by
  simp [qdEquivConcrete, qdToConcrete]

private lemma qdEquiv_tau : qdEquivConcrete QD.τ = ⟨0, 1⟩ := by
  simp [qdEquivConcrete, qdToConcrete]

private lemma map_qdG0 :
    qdG₀.map qdEquivConcrete.toMonoidHom =
      mkConcreteQDSubgroup sG0 (by decide) (by decide) (by decide) := by
  refine subgroup_map_closure_eq_mk _ _ _ ?_ ?_
  · rintro g (rfl | rfl)
    · rw [map_pow, qdEquiv_sigma]; decide
    · rw [qdEquiv_tau]; decide
  · intro x hx
    have h1 : (⟨2, 0⟩ : ConcreteQD) ∈ Subgroup.closure (qdEquivConcrete '' {QD.σ ^ 2, QD.τ}) :=
      Subgroup.subset_closure ⟨QD.σ ^ 2, by simp, by rw [map_pow, qdEquiv_sigma]; decide⟩
    have h2 : (⟨0, 1⟩ : ConcreteQD) ∈ Subgroup.closure (qdEquivConcrete '' {QD.σ ^ 2, QD.τ}) :=
      Subgroup.subset_closure ⟨QD.τ, by simp, qdEquiv_tau⟩
    have h4 : (⟨4, 0⟩ : ConcreteQD) ∈ Subgroup.closure (qdEquivConcrete '' {QD.σ ^ 2, QD.τ}) :=
      show (⟨2, 0⟩ : ConcreteQD) * ⟨2, 0⟩ ∈ _ from Subgroup.mul_mem _ h1 h1
    have h6 : (⟨6, 0⟩ : ConcreteQD) ∈ Subgroup.closure (qdEquivConcrete '' {QD.σ ^ 2, QD.τ}) :=
      show (⟨4, 0⟩ : ConcreteQD) * ⟨2, 0⟩ ∈ _ from Subgroup.mul_mem _ h4 h1
    simp only [sG0, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact h2
    · exact h1
    · exact show (⟨2, 0⟩ : ConcreteQD) * ⟨0, 1⟩ ∈ _ from Subgroup.mul_mem _ h1 h2
    · exact h4
    · exact show (⟨4, 0⟩ : ConcreteQD) * ⟨0, 1⟩ ∈ _ from Subgroup.mul_mem _ h4 h2
    · exact h6
    · exact show (⟨6, 0⟩ : ConcreteQD) * ⟨0, 1⟩ ∈ _ from Subgroup.mul_mem _ h6 h2

private lemma map_qdG1 :
    qdG₁.map qdEquivConcrete.toMonoidHom =
      mkConcreteQDSubgroup sG1 (by decide) (by decide) (by decide) := by
  refine subgroup_map_closure_eq_mk _ _ _ ?_ ?_
  · rintro g rfl
    rw [qdEquiv_sigma]; decide
  · intro x hx
    have h1 : (⟨1, 0⟩ : ConcreteQD) ∈ Subgroup.closure (qdEquivConcrete '' {QD.σ}) :=
      Subgroup.subset_closure ⟨QD.σ, by simp, qdEquiv_sigma⟩
    have hpow (k : ℕ) : (⟨(k : ZMod 8), 0⟩ : ConcreteQD) ∈
        Subgroup.closure (qdEquivConcrete '' {QD.σ}) := by
      rw [← concreteQD_pow_sigma k]
      exact Subgroup.pow_mem _ h1 k
    simp only [sG1, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpow 0
    · exact hpow 1
    · exact hpow 2
    · exact hpow 3
    · exact hpow 4
    · exact hpow 5
    · exact hpow 6
    · exact hpow 7

private lemma map_qdG2 :
    qdG₂.map qdEquivConcrete.toMonoidHom =
      mkConcreteQDSubgroup sG2 (by decide) (by decide) (by decide) := by
  refine subgroup_map_closure_eq_mk _ _ _ ?_ ?_
  · rintro g (rfl | rfl)
    · rw [map_pow, qdEquiv_sigma]; decide
    · rw [map_mul, qdEquiv_tau, qdEquiv_sigma]; decide
  · intro x hx
    have h1 : (⟨2, 0⟩ : ConcreteQD) ∈
        Subgroup.closure (qdEquivConcrete '' {QD.σ ^ 2, QD.τ * QD.σ}) :=
      Subgroup.subset_closure ⟨QD.σ ^ 2, by simp, by rw [map_pow, qdEquiv_sigma]; decide⟩
    have h2 : (⟨3, 1⟩ : ConcreteQD) ∈
        Subgroup.closure (qdEquivConcrete '' {QD.σ ^ 2, QD.τ * QD.σ}) :=
      Subgroup.subset_closure ⟨QD.τ * QD.σ, by simp, by
        rw [map_mul, qdEquiv_tau, qdEquiv_sigma]; decide⟩
    have h4 : (⟨4, 0⟩ : ConcreteQD) ∈
        Subgroup.closure (qdEquivConcrete '' {QD.σ ^ 2, QD.τ * QD.σ}) :=
      show (⟨2, 0⟩ : ConcreteQD) * ⟨2, 0⟩ ∈ _ from Subgroup.mul_mem _ h1 h1
    have h6 : (⟨6, 0⟩ : ConcreteQD) ∈
        Subgroup.closure (qdEquivConcrete '' {QD.σ ^ 2, QD.τ * QD.σ}) :=
      show (⟨4, 0⟩ : ConcreteQD) * ⟨2, 0⟩ ∈ _ from Subgroup.mul_mem _ h4 h1
    simp only [sG2, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact show (⟨6, 0⟩ : ConcreteQD) * ⟨3, 1⟩ ∈ _ from Subgroup.mul_mem _ h6 h2
    · exact h1
    · exact h2
    · exact h4
    · exact show (⟨2, 0⟩ : ConcreteQD) * ⟨3, 1⟩ ∈ _ from Subgroup.mul_mem _ h1 h2
    · exact h6
    · exact show (⟨4, 0⟩ : ConcreteQD) * ⟨3, 1⟩ ∈ _ from Subgroup.mul_mem _ h4 h2

private lemma map_qdH0 :
    qdH₀.map qdEquivConcrete.toMonoidHom =
      mkConcreteQDSubgroup sH0 (by decide) (by decide) (by decide) := by
  refine subgroup_map_closure_eq_mk _ _ _ ?_ ?_
  · rintro g (rfl | rfl)
    · rw [map_pow, qdEquiv_sigma]; decide
    · rw [qdEquiv_tau]; decide
  · intro x hx
    have h1 : (⟨4, 0⟩ : ConcreteQD) ∈ Subgroup.closure (qdEquivConcrete '' {QD.σ ^ 4, QD.τ}) :=
      Subgroup.subset_closure ⟨QD.σ ^ 4, by simp, by rw [map_pow, qdEquiv_sigma]; decide⟩
    have h2 : (⟨0, 1⟩ : ConcreteQD) ∈ Subgroup.closure (qdEquivConcrete '' {QD.σ ^ 4, QD.τ}) :=
      Subgroup.subset_closure ⟨QD.τ, by simp, qdEquiv_tau⟩
    simp only [sH0, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact h2
    · exact h1
    · exact show (⟨4, 0⟩ : ConcreteQD) * ⟨0, 1⟩ ∈ _ from Subgroup.mul_mem _ h1 h2

private lemma map_qdH1 :
    qdH₁.map qdEquivConcrete.toMonoidHom =
      mkConcreteQDSubgroup sH1 (by decide) (by decide) (by decide) := by
  refine subgroup_map_closure_eq_mk _ _ _ ?_ ?_
  · rintro g rfl
    rw [map_mul, map_pow, qdEquiv_tau, qdEquiv_sigma]; decide
  · intro x hx
    have h1 : (⟨6, 1⟩ : ConcreteQD) ∈ Subgroup.closure (qdEquivConcrete '' {QD.τ * QD.σ ^ 2}) :=
      Subgroup.subset_closure ⟨QD.τ * QD.σ ^ 2, by simp, by
        rw [map_mul, map_pow, qdEquiv_tau, qdEquiv_sigma]; decide⟩
    simp only [sH1, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Subgroup.one_mem _
    · exact h1

private lemma map_qdH2 :
    qdH₂.map qdEquivConcrete.toMonoidHom =
      mkConcreteQDSubgroup sH2 (by decide) (by decide) (by decide) := by
  refine subgroup_map_closure_eq_mk _ _ _ ?_ ?_
  · rintro g rfl
    rw [qdEquiv_tau]; decide
  · intro x hx
    have h1 : (⟨0, 1⟩ : ConcreteQD) ∈ Subgroup.closure (qdEquivConcrete '' {QD.τ}) :=
      Subgroup.subset_closure ⟨QD.τ, by simp, qdEquiv_tau⟩
    simp only [sH2, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Subgroup.one_mem _
    · exact h1

private lemma map_qdH3 :
    qdH₃.map qdEquivConcrete.toMonoidHom =
      mkConcreteQDSubgroup sH3 (by decide) (by decide) (by decide) := by
  refine subgroup_map_closure_eq_mk _ _ _ ?_ ?_
  · rintro g rfl
    rw [map_pow, qdEquiv_sigma]; decide
  · intro x hx
    have h1 : (⟨4, 0⟩ : ConcreteQD) ∈ Subgroup.closure (qdEquivConcrete '' {QD.σ ^ 4}) :=
      Subgroup.subset_closure ⟨QD.σ ^ 4, by simp, by rw [map_pow, qdEquiv_sigma]; decide⟩
    simp only [sH3, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Subgroup.one_mem _
    · exact h1

private lemma map_A0 :
    (df2511Groups 0).map qdEquivConcrete.toMonoidHom =
      mkConcreteQDSubgroup sA0 (by decide) (by decide) (by decide) := by
  refine subgroup_map_closure_eq_mk _ _ _ ?_ ?_
  · rintro g (rfl | rfl)
    · rw [map_pow, qdEquiv_sigma]; decide
    · rw [map_mul, map_pow, qdEquiv_tau, qdEquiv_sigma]; decide
  · intro x hx
    have h1 : (⟨4, 0⟩ : ConcreteQD) ∈ Subgroup.closure (qdEquivConcrete '' df2511Ans 0) :=
      Subgroup.subset_closure ⟨QD.σ ^ 4, by rw [df2511Ans_zero]; simp, by
        rw [map_pow, qdEquiv_sigma]; decide⟩
    have h2 : (⟨6, 1⟩ : ConcreteQD) ∈ Subgroup.closure (qdEquivConcrete '' df2511Ans 0) :=
      Subgroup.subset_closure ⟨QD.τ * QD.σ ^ 2, by rw [df2511Ans_zero]; simp, by
        rw [map_mul, map_pow, qdEquiv_tau, qdEquiv_sigma]; decide⟩
    simp only [sA0, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact show (⟨4, 0⟩ : ConcreteQD) * ⟨6, 1⟩ ∈ _ from Subgroup.mul_mem _ h1 h2
    · exact h1
    · exact h2

private lemma map_A1 :
    (df2511Groups 1).map qdEquivConcrete.toMonoidHom =
      mkConcreteQDSubgroup sA1 (by decide) (by decide) (by decide) := by
  refine subgroup_map_closure_eq_mk _ _ _ ?_ ?_
  · rintro g rfl
    rw [map_pow, qdEquiv_sigma]; decide
  · intro x hx
    have h1 : (⟨2, 0⟩ : ConcreteQD) ∈ Subgroup.closure (qdEquivConcrete '' df2511Ans 1) :=
      Subgroup.subset_closure ⟨QD.σ ^ 2, by rw [df2511Ans_one]; simp, by
        rw [map_pow, qdEquiv_sigma]; decide⟩
    have h4 : (⟨4, 0⟩ : ConcreteQD) ∈ Subgroup.closure (qdEquivConcrete '' df2511Ans 1) :=
      show (⟨2, 0⟩ : ConcreteQD) * ⟨2, 0⟩ ∈ _ from Subgroup.mul_mem _ h1 h1
    simp only [sA1, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact h1
    · exact h4
    · exact show (⟨4, 0⟩ : ConcreteQD) * ⟨2, 0⟩ ∈ _ from Subgroup.mul_mem _ h4 h1

private lemma map_A2 :
    (df2511Groups 2).map qdEquivConcrete.toMonoidHom =
      mkConcreteQDSubgroup sA2 (by decide) (by decide) (by decide) := by
  refine subgroup_map_closure_eq_mk _ _ _ ?_ ?_
  · rintro g rfl
    rw [map_mul, qdEquiv_sigma, qdEquiv_tau]; decide
  · intro x hx
    have h1 : (⟨1, 1⟩ : ConcreteQD) ∈ Subgroup.closure (qdEquivConcrete '' df2511Ans 2) :=
      Subgroup.subset_closure ⟨QD.σ * QD.τ, by rw [df2511Ans_two]; simp, by
        rw [map_mul, qdEquiv_sigma, qdEquiv_tau]; decide⟩
    have h4 : (⟨4, 0⟩ : ConcreteQD) ∈ Subgroup.closure (qdEquivConcrete '' df2511Ans 2) :=
      show (⟨1, 1⟩ : ConcreteQD) * ⟨1, 1⟩ ∈ _ from Subgroup.mul_mem _ h1 h1
    simp only [sA2, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact h1
    · exact h4
    · exact show (⟨4, 0⟩ : ConcreteQD) * ⟨1, 1⟩ ∈ _ from Subgroup.mul_mem _ h4 h1

private lemma map_A3 :
    (df2511Groups 3).map qdEquivConcrete.toMonoidHom =
      mkConcreteQDSubgroup sA3 (by decide) (by decide) (by decide) := by
  refine subgroup_map_closure_eq_mk _ _ _ ?_ ?_
  · rintro g rfl
    rw [map_mul, qdEquiv_tau, qdEquiv_sigma]; decide
  · intro x hx
    have h1 : (⟨3, 1⟩ : ConcreteQD) ∈ Subgroup.closure (qdEquivConcrete '' df2511Ans 3) :=
      Subgroup.subset_closure ⟨QD.τ * QD.σ, by rw [df2511Ans_three]; simp, by
        rw [map_mul, qdEquiv_tau, qdEquiv_sigma]; decide⟩
    have h4 : (⟨4, 0⟩ : ConcreteQD) ∈ Subgroup.closure (qdEquivConcrete '' df2511Ans 3) :=
      show (⟨3, 1⟩ : ConcreteQD) * ⟨3, 1⟩ ∈ _ from Subgroup.mul_mem _ h1 h1
    simp only [sA3, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact h1
    · exact h4
    · exact show (⟨4, 0⟩ : ConcreteQD) * ⟨3, 1⟩ ∈ _ from Subgroup.mul_mem _ h4 h1

private lemma map_A4 :
    (df2511Groups 4).map qdEquivConcrete.toMonoidHom =
      mkConcreteQDSubgroup sA4 (by decide) (by decide) (by decide) := by
  refine subgroup_map_closure_eq_mk _ _ _ ?_ ?_
  · rintro g rfl
    rw [map_mul, map_pow, qdEquiv_sigma, qdEquiv_tau]; decide
  · intro x hx
    have h1 : (⟨2, 1⟩ : ConcreteQD) ∈ Subgroup.closure (qdEquivConcrete '' df2511Ans 4) :=
      Subgroup.subset_closure ⟨QD.σ ^ 2 * QD.τ, by rw [df2511Ans_four]; simp, by
        rw [map_mul, map_pow, qdEquiv_sigma, qdEquiv_tau]; decide⟩
    simp only [sA4, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Subgroup.one_mem _
    · exact h1

private lemma map_A5 :
    (df2511Groups 5).map qdEquivConcrete.toMonoidHom =
      mkConcreteQDSubgroup sA5 (by decide) (by decide) (by decide) := by
  refine subgroup_map_closure_eq_mk _ _ _ ?_ ?_
  · rintro g rfl
    rw [map_mul, map_pow, qdEquiv_sigma, qdEquiv_tau]; decide
  · intro x hx
    have h1 : (⟨4, 1⟩ : ConcreteQD) ∈ Subgroup.closure (qdEquivConcrete '' df2511Ans 5) :=
      Subgroup.subset_closure ⟨QD.σ ^ 4 * QD.τ, by rw [df2511Ans_five]; simp, by
        rw [map_mul, map_pow, qdEquiv_sigma, qdEquiv_tau]; decide⟩
    simp only [sA5, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Subgroup.one_mem _
    · exact h1

private lemma map_bot_qd :
    (⊥ : Subgroup QD).map qdEquivConcrete.toMonoidHom =
      mkConcreteQDSubgroup ({⟨0, 0⟩} : Finset ConcreteQD) (by decide) (by decide) (by decide) := by
  ext x
  simp [mkConcreteQDSubgroup]
  rfl

private lemma lt_of_map_ssubset {H K : Subgroup QD} {s t : Finset ConcreteQD}
    {h1s : (1 : ConcreteQD) ∈ s} {hmuls : ∀ x ∈ s, ∀ y ∈ s, x * y ∈ s}
    {hinvs : ∀ x ∈ s, x⁻¹ ∈ s}
    {h1t : (1 : ConcreteQD) ∈ t} {hmult : ∀ x ∈ t, ∀ y ∈ t, x * y ∈ t}
    {hinvt : ∀ x ∈ t, x⁻¹ ∈ t}
    (hH : H.map qdEquivConcrete.toMonoidHom = mkConcreteQDSubgroup s h1s hmuls hinvs)
    (hK : K.map qdEquivConcrete.toMonoidHom = mkConcreteQDSubgroup t h1t hmult hinvt)
    (hst : s ⊂ t) : H < K := by
  rw [← (subgroupOrderIsoOfMulEquiv qdEquivConcrete).lt_iff_lt]
  change H.map qdEquivConcrete.toMonoidHom < K.map qdEquivConcrete.toMonoidHom
  rw [hH, hK]
  rw [lt_iff_le_and_ne]
  refine ⟨fun x hx ↦ hst.1 hx, fun heq ↦ hst.2 ?_⟩
  intro x hx
  have hx' : x ∈ (mkConcreteQDSubgroup t h1t hmult hinvt : Set ConcreteQD) := hx
  rw [← heq] at hx'
  exact hx'

/-- Dummit–Foote Exercise 2.5.11, part 1 (`DF_2_5_11_1`, Appendix A.4, `main.tex:1218`): each of the
six proposed generating sets in `df2511Ans` is finite and has at most 2 elements. -/
theorem df_2_5_11_1 : ∀ i : Fin 6, Finite (df2511Ans i) ∧ (df2511Ans i).ncard ≤ 2
  | 0 => by
    rw [df2511Ans_zero]
    refine ⟨((Set.finite_singleton _).insert _).to_subtype, ?_⟩
    exact le_trans (Set.ncard_insert_le _ _) (by simp [Set.ncard_singleton])
  | 1 => by
    rw [df2511Ans_one]
    exact ⟨(Set.finite_singleton _).to_subtype, by simp [Set.ncard_singleton]⟩
  | 2 => by
    rw [df2511Ans_two]
    exact ⟨(Set.finite_singleton _).to_subtype, by simp [Set.ncard_singleton]⟩
  | 3 => by
    rw [df2511Ans_three]
    exact ⟨(Set.finite_singleton _).to_subtype, by simp [Set.ncard_singleton]⟩
  | 4 => by
    rw [df2511Ans_four]
    exact ⟨(Set.finite_singleton _).to_subtype, by simp [Set.ncard_singleton]⟩
  | 5 => by
    rw [df2511Ans_five]
    exact ⟨(Set.finite_singleton _).to_subtype, by simp [Set.ncard_singleton]⟩

/-- Dummit–Foote Exercise 2.5.11, part 2 (`DF_2_5_11_2`, Appendix A.4 & Figure 2,
`main.tex:1221-1237`): the six subgroups `A₀, …, A₅` satisfy every inclusion relation of the
quasidihedral subgroup lattice diagram together with `A₂ ≠ A₃`. -/
theorem df_2_5_11_2 :
    df2511Groups 0 < qdG₀ ∧
    qdH₁ < df2511Groups 0 ∧
    qdH₃ < df2511Groups 0 ∧
    df2511Groups 1 < qdG₀ ∧
    df2511Groups 1 < qdG₁ ∧
    df2511Groups 1 < qdG₂ ∧
    qdH₃ < df2511Groups 1 ∧
    df2511Groups 2 < qdG₂ ∧
    qdH₃ < df2511Groups 2 ∧
    df2511Groups 3 < qdG₂ ∧
    qdH₃ < df2511Groups 3 ∧
    df2511Groups 2 ≠ df2511Groups 3 ∧
    df2511Groups 4 < df2511Groups 0 ∧
    ⊥ < df2511Groups 4 ∧
    df2511Groups 5 < qdH₀ ∧
    ⊥ < df2511Groups 5 := by
  refine ⟨lt_of_map_ssubset map_A0 map_qdG0 (by decide),
    lt_of_map_ssubset map_qdH1 map_A0 (by decide),
    lt_of_map_ssubset map_qdH3 map_A0 (by decide),
    lt_of_map_ssubset map_A1 map_qdG0 (by decide),
    lt_of_map_ssubset map_A1 map_qdG1 (by decide),
    lt_of_map_ssubset map_A1 map_qdG2 (by decide),
    lt_of_map_ssubset map_qdH3 map_A1 (by decide),
    lt_of_map_ssubset map_A2 map_qdG2 (by decide),
    lt_of_map_ssubset map_qdH3 map_A2 (by decide),
    lt_of_map_ssubset map_A3 map_qdG2 (by decide),
    lt_of_map_ssubset map_qdH3 map_A3 (by decide),
    ?_,
    lt_of_map_ssubset map_A4 map_A0 (by decide),
    lt_of_map_ssubset map_bot_qd map_A4 (by decide),
    lt_of_map_ssubset map_A5 map_qdH0 (by decide),
    lt_of_map_ssubset map_bot_qd map_A5 (by decide)⟩
  intro heq
  have hmap : (df2511Groups 2).map qdEquivConcrete.toMonoidHom =
      (df2511Groups 3).map qdEquivConcrete.toMonoidHom := congr_arg _ heq
  rw [map_A2, map_A3] at hmap
  have hmem : (⟨1, 1⟩ : ConcreteQD) ∈ sA3 := by
    have h1 : (⟨1, 1⟩ : ConcreteQD) ∈
        mkConcreteQDSubgroup sA2 (by decide) (by decide) (by decide) := by
      change (⟨1, 1⟩ : ConcreteQD) ∈ sA2
      decide
    rw [hmap] at h1
    exact h1
  exact absurd hmem (by decide)

private def allConcreteQDSubgroupSets : List (Finset ConcreteQD) :=
  [Finset.univ, sG0, sG1, sG2, sA0, sH0, sA1, sA2, sA3, sH1, sA4, sA5, sH2, sH3, {⟨0, 0⟩}]

private lemma subset_sH0_classify (t : Finset ConcreteQD) (hsub : t ⊆ sH0)
    (ht1 : (1 : ConcreteQD) ∈ t) (htmul : ∀ x ∈ t, ∀ y ∈ t, x * y ∈ t) :
    t ∈ allConcreteQDSubgroupSets := by
  by_cases h01 : (⟨0, 1⟩ : ConcreteQD) ∈ t
  · by_cases h40 : (⟨4, 0⟩ : ConcreteQD) ∈ t
    · have h41 : (⟨4, 1⟩ : ConcreteQD) ∈ t :=
        (show (⟨4, 0⟩ : ConcreteQD) * ⟨0, 1⟩ = ⟨4, 1⟩ by decide) ▸ htmul _ h40 _ h01
      have hEq : t = sH0 := Finset.Subset.antisymm hsub fun x hx ↦ by
        simp only [sH0, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      rw [hEq]; simp [allConcreteQDSubgroupSets]
    · by_cases h41 : (⟨4, 1⟩ : ConcreteQD) ∈ t
      · exact absurd ((show (⟨0, 1⟩ : ConcreteQD) * ⟨4, 1⟩ = ⟨4, 0⟩ by decide) ▸
          htmul _ h01 _ h41) h40
      · have hEq : t = sH2 := Finset.Subset.antisymm (fun x hx ↦ by
          have hm := hsub hx
          simp only [sH0, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · decide
          · decide
          · exact absurd hx h40
          · exact absurd hx h41) (fun x hx ↦ by
          simp only [sH2, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
        rw [hEq]; simp [allConcreteQDSubgroupSets]
  · by_cases h40 : (⟨4, 0⟩ : ConcreteQD) ∈ t
    · by_cases h41 : (⟨4, 1⟩ : ConcreteQD) ∈ t
      · exact absurd ((show (⟨4, 0⟩ : ConcreteQD) * ⟨4, 1⟩ = ⟨0, 1⟩ by decide) ▸
          htmul _ h40 _ h41) h01
      · have hEq : t = sH3 := Finset.Subset.antisymm (fun x hx ↦ by
          have hm := hsub hx
          simp only [sH0, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · decide
          · exact absurd hx h01
          · decide
          · exact absurd hx h41) (fun x hx ↦ by
          simp only [sH3, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
        rw [hEq]; simp [allConcreteQDSubgroupSets]
    · by_cases h41 : (⟨4, 1⟩ : ConcreteQD) ∈ t
      · have hEq : t = sA5 := Finset.Subset.antisymm (fun x hx ↦ by
          have hm := hsub hx
          simp only [sH0, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · decide
          · exact absurd hx h01
          · exact absurd hx h40
          · decide) (fun x hx ↦ by
          simp only [sA5, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
        rw [hEq]; simp [allConcreteQDSubgroupSets]
      · have hEq : t = {⟨0, 0⟩} := Finset.Subset.antisymm (fun x hx ↦ by
          have hm := hsub hx
          simp only [sH0, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · decide
          · exact absurd hx h01
          · exact absurd hx h40
          · exact absurd hx h41) (fun x hx ↦ by
          simp only [Finset.mem_singleton] at hx
          rw [hx]; exact ht1)
        rw [hEq]; simp [allConcreteQDSubgroupSets]

private lemma subset_sA0_classify (t : Finset ConcreteQD) (hsub : t ⊆ sA0)
    (ht1 : (1 : ConcreteQD) ∈ t) (htmul : ∀ x ∈ t, ∀ y ∈ t, x * y ∈ t) :
    t ∈ allConcreteQDSubgroupSets := by
  by_cases h21 : (⟨2, 1⟩ : ConcreteQD) ∈ t
  · by_cases h40 : (⟨4, 0⟩ : ConcreteQD) ∈ t
    · have h61 : (⟨6, 1⟩ : ConcreteQD) ∈ t :=
        (show (⟨4, 0⟩ : ConcreteQD) * ⟨2, 1⟩ = ⟨6, 1⟩ by decide) ▸ htmul _ h40 _ h21
      have hEq : t = sA0 := Finset.Subset.antisymm hsub fun x hx ↦ by
        simp only [sA0, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      rw [hEq]; simp [allConcreteQDSubgroupSets]
    · by_cases h61 : (⟨6, 1⟩ : ConcreteQD) ∈ t
      · exact absurd ((show (⟨2, 1⟩ : ConcreteQD) * ⟨6, 1⟩ = ⟨4, 0⟩ by decide) ▸
          htmul _ h21 _ h61) h40
      · have hEq : t = sA4 := Finset.Subset.antisymm (fun x hx ↦ by
          have hm := hsub hx
          simp only [sA0, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · decide
          · decide
          · exact absurd hx h40
          · exact absurd hx h61) (fun x hx ↦ by
          simp only [sA4, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
        rw [hEq]; simp [allConcreteQDSubgroupSets]
  · by_cases h40 : (⟨4, 0⟩ : ConcreteQD) ∈ t
    · by_cases h61 : (⟨6, 1⟩ : ConcreteQD) ∈ t
      · exact absurd ((show (⟨4, 0⟩ : ConcreteQD) * ⟨6, 1⟩ = ⟨2, 1⟩ by decide) ▸
          htmul _ h40 _ h61) h21
      · have hEq : t = sH3 := Finset.Subset.antisymm (fun x hx ↦ by
          have hm := hsub hx
          simp only [sA0, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · decide
          · exact absurd hx h21
          · decide
          · exact absurd hx h61) (fun x hx ↦ by
          simp only [sH3, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
        rw [hEq]; simp [allConcreteQDSubgroupSets]
    · by_cases h61 : (⟨6, 1⟩ : ConcreteQD) ∈ t
      · have hEq : t = sH1 := Finset.Subset.antisymm (fun x hx ↦ by
          have hm := hsub hx
          simp only [sA0, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · decide
          · exact absurd hx h21
          · exact absurd hx h40
          · decide) (fun x hx ↦ by
          simp only [sH1, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
        rw [hEq]; simp [allConcreteQDSubgroupSets]
      · have hEq : t = {⟨0, 0⟩} := Finset.Subset.antisymm (fun x hx ↦ by
          have hm := hsub hx
          simp only [sA0, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · decide
          · exact absurd hx h21
          · exact absurd hx h40
          · exact absurd hx h61) (fun x hx ↦ by
          simp only [Finset.mem_singleton] at hx
          rw [hx]; exact ht1)
        rw [hEq]; simp [allConcreteQDSubgroupSets]

private lemma subset_sG0_classify (t : Finset ConcreteQD) (hsub : t ⊆ sG0)
    (ht1 : (1 : ConcreteQD) ∈ t) (htmul : ∀ x ∈ t, ∀ y ∈ t, x * y ∈ t) :
    t ∈ allConcreteQDSubgroupSets := by
  by_cases h20 : (⟨2, 0⟩ : ConcreteQD) ∈ t ∨ (⟨6, 0⟩ : ConcreteQD) ∈ t
  · have h2 : (⟨2, 0⟩ : ConcreteQD) ∈ t := by
      rcases h20 with h | h
      · exact h
      · have h3 : (⟨6, 0⟩ : ConcreteQD) * ⟨6, 0⟩ * ⟨6, 0⟩ = ⟨2, 0⟩ := by decide
        exact h3 ▸ htmul _ (htmul _ h _ h) _ h
    have h4 : (⟨4, 0⟩ : ConcreteQD) ∈ t :=
      (show (⟨2, 0⟩ : ConcreteQD) * ⟨2, 0⟩ = ⟨4, 0⟩ by decide) ▸ htmul _ h2 _ h2
    have h6 : (⟨6, 0⟩ : ConcreteQD) ∈ t :=
      (show (⟨4, 0⟩ : ConcreteQD) * ⟨2, 0⟩ = ⟨6, 0⟩ by decide) ▸ htmul _ h4 _ h2
    have hA1 : sA1 ⊆ t := by
      intro x hx
      simp only [sA1, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ht1
      · exact h2
      · exact h4
      · exact h6
    by_cases hb1 : ∃ x ∈ t, x.b = 1
    · rcases hb1 with ⟨⟨a0, b0⟩, hx0, rfl⟩
      have ha0 : a0 = 0 ∨ a0 = 2 ∨ a0 = 4 ∨ a0 = 6 := by
        have hmem := hsub hx0
        simp only [sG0, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h | h | h | h | h <;>
          first | (cases h; decide) | (exfalso; cases h)
      have hG0 : t = sG0 := by
        apply Finset.Subset.antisymm hsub
        intro x hx
        simp only [sG0, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ht1
        · rcases ha0 with rfl | rfl | rfl | rfl
          · exact hx0
          · exact (show (⟨6, 0⟩ : ConcreteQD) * ⟨2, 1⟩ = ⟨0, 1⟩ by decide) ▸ htmul _ h6 _ hx0
          · exact (show (⟨4, 0⟩ : ConcreteQD) * ⟨4, 1⟩ = ⟨0, 1⟩ by decide) ▸ htmul _ h4 _ hx0
          · exact (show (⟨2, 0⟩ : ConcreteQD) * ⟨6, 1⟩ = ⟨0, 1⟩ by decide) ▸ htmul _ h2 _ hx0
        · exact h2
        · rcases ha0 with rfl | rfl | rfl | rfl
          · exact (show (⟨2, 0⟩ : ConcreteQD) * ⟨0, 1⟩ = ⟨2, 1⟩ by decide) ▸ htmul _ h2 _ hx0
          · exact hx0
          · exact (show (⟨6, 0⟩ : ConcreteQD) * ⟨4, 1⟩ = ⟨2, 1⟩ by decide) ▸ htmul _ h6 _ hx0
          · exact (show (⟨4, 0⟩ : ConcreteQD) * ⟨6, 1⟩ = ⟨2, 1⟩ by decide) ▸ htmul _ h4 _ hx0
        · exact h4
        · rcases ha0 with rfl | rfl | rfl | rfl
          · exact (show (⟨4, 0⟩ : ConcreteQD) * ⟨0, 1⟩ = ⟨4, 1⟩ by decide) ▸ htmul _ h4 _ hx0
          · exact (show (⟨2, 0⟩ : ConcreteQD) * ⟨2, 1⟩ = ⟨4, 1⟩ by decide) ▸ htmul _ h2 _ hx0
          · exact hx0
          · exact (show (⟨6, 0⟩ : ConcreteQD) * ⟨6, 1⟩ = ⟨4, 1⟩ by decide) ▸ htmul _ h6 _ hx0
        · exact h6
        · rcases ha0 with rfl | rfl | rfl | rfl
          · exact (show (⟨6, 0⟩ : ConcreteQD) * ⟨0, 1⟩ = ⟨6, 1⟩ by decide) ▸ htmul _ h6 _ hx0
          · exact (show (⟨4, 0⟩ : ConcreteQD) * ⟨2, 1⟩ = ⟨6, 1⟩ by decide) ▸ htmul _ h4 _ hx0
          · exact (show (⟨2, 0⟩ : ConcreteQD) * ⟨4, 1⟩ = ⟨6, 1⟩ by decide) ▸ htmul _ h2 _ hx0
          · exact hx0
      rw [hG0]; simp [allConcreteQDSubgroupSets]
    · have hEq : t = sA1 := by
        apply Finset.Subset.antisymm _ hA1
        intro x hx
        have hmem := hsub hx
        simp only [sG0, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · exact absurd ⟨⟨0, 1⟩, hx, rfl⟩ hb1
        · decide
        · exact absurd ⟨⟨2, 1⟩, hx, rfl⟩ hb1
        · decide
        · exact absurd ⟨⟨4, 1⟩, hx, rfl⟩ hb1
        · decide
        · exact absurd ⟨⟨6, 1⟩, hx, rfl⟩ hb1
      rw [hEq]; simp [allConcreteQDSubgroupSets]
  · push Not at h20
    by_cases hH0 : (⟨0, 1⟩ : ConcreteQD) ∈ t ∨ (⟨4, 1⟩ : ConcreteQD) ∈ t
    · refine subset_sH0_classify t ?_ ht1 htmul
      intro x hx
      have hmem := hsub hx
      simp only [sG0, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · exact absurd hx h20.1
      · exfalso
        rcases hH0 with h01 | h41
        · exact h20.2 ((show (⟨0, 1⟩ : ConcreteQD) * ⟨2, 1⟩ = ⟨6, 0⟩ by decide) ▸ htmul _ h01 _ hx)
        · exact h20.1 ((show (⟨4, 1⟩ : ConcreteQD) * ⟨2, 1⟩ = ⟨2, 0⟩ by decide) ▸ htmul _ h41 _ hx)
      · decide
      · decide
      · exact absurd hx h20.2
      · exfalso
        rcases hH0 with h01 | h41
        · exact h20.1 ((show (⟨0, 1⟩ : ConcreteQD) * ⟨6, 1⟩ = ⟨2, 0⟩ by decide) ▸ htmul _ h01 _ hx)
        · exact h20.2 ((show (⟨4, 1⟩ : ConcreteQD) * ⟨6, 1⟩ = ⟨6, 0⟩ by decide) ▸ htmul _ h41 _ hx)
    · push Not at hH0
      refine subset_sA0_classify t ?_ ht1 htmul
      intro x hx
      have hmem := hsub hx
      simp only [sG0, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · exact absurd hx hH0.1
      · exact absurd hx h20.1
      · decide
      · decide
      · exact absurd hx hH0.2
      · exact absurd hx h20.2
      · decide

private lemma subset_sG2_classify (t : Finset ConcreteQD) (hsub : t ⊆ sG2)
    (ht1 : (1 : ConcreteQD) ∈ t) (htmul : ∀ x ∈ t, ∀ y ∈ t, x * y ∈ t)
    (hodd : ∃ x ∈ t, x.b = 1 ∧ (x.a = 1 ∨ x.a = 3 ∨ x.a = 5 ∨ x.a = 7)) :
    t ∈ allConcreteQDSubgroupSets := by
  by_cases h15 : (⟨1, 1⟩ : ConcreteQD) ∈ t ∨ (⟨5, 1⟩ : ConcreteQD) ∈ t
  · have h11 : (⟨1, 1⟩ : ConcreteQD) ∈ t := by
      rcases h15 with h | h
      · exact h
      · have h3 : (⟨5, 1⟩ : ConcreteQD) * ⟨5, 1⟩ * ⟨5, 1⟩ = ⟨1, 1⟩ := by decide
        exact h3 ▸ htmul _ (htmul _ h _ h) _ h
    have h40 : (⟨4, 0⟩ : ConcreteQD) ∈ t :=
      (show (⟨1, 1⟩ : ConcreteQD) * ⟨1, 1⟩ = ⟨4, 0⟩ by decide) ▸ htmul _ h11 _ h11
    have h51 : (⟨5, 1⟩ : ConcreteQD) ∈ t :=
      (show (⟨4, 0⟩ : ConcreteQD) * ⟨1, 1⟩ = ⟨5, 1⟩ by decide) ▸ htmul _ h40 _ h11
    have hA2 : sA2 ⊆ t := by
      intro x hx
      simp only [sA2, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ht1
      · exact h11
      · exact h40
      · exact h51
    by_cases hrest : ∃ x ∈ t, x ∉ sA2
    · rcases hrest with ⟨x, hx, hxnot⟩
      have h20 : (⟨2, 0⟩ : ConcreteQD) ∈ t := by
        have hmem := hsub hx
        simp only [sG2, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (by decide) hxnot
        · exact absurd (by decide) hxnot
        · exact hx
        · exact (show (⟨3, 1⟩ : ConcreteQD) * ⟨5, 1⟩ = ⟨2, 0⟩ by decide) ▸ htmul _ hx _ h51
        · exact absurd (by decide) hxnot
        · exact absurd (by decide) hxnot
        · exact (show (⟨4, 0⟩ : ConcreteQD) * ⟨6, 0⟩ = ⟨2, 0⟩ by decide) ▸ htmul _ h40 _ hx
        · exact (show (⟨7, 1⟩ : ConcreteQD) * ⟨1, 1⟩ = ⟨2, 0⟩ by decide) ▸ htmul _ hx _ h11
      have hG2 : t = sG2 := by
        apply Finset.Subset.antisymm hsub
        intro y hy
        simp only [sG2, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ht1
        · exact h11
        · exact h20
        · exact (show (⟨2, 0⟩ : ConcreteQD) * ⟨1, 1⟩ = ⟨3, 1⟩ by decide) ▸ htmul _ h20 _ h11
        · exact h40
        · exact h51
        · exact (show (⟨4, 0⟩ : ConcreteQD) * ⟨2, 0⟩ = ⟨6, 0⟩ by decide) ▸ htmul _ h40 _ h20
        · exact (show (⟨2, 0⟩ : ConcreteQD) * ⟨5, 1⟩ = ⟨7, 1⟩ by decide) ▸ htmul _ h20 _ h51
      rw [hG2]; simp [allConcreteQDSubgroupSets]
    · push Not at hrest
      have hEq : t = sA2 := Finset.Subset.antisymm hrest hA2
      rw [hEq]; simp [allConcreteQDSubgroupSets]
  · push Not at h15
    have h37 : (⟨3, 1⟩ : ConcreteQD) ∈ t ∨ (⟨7, 1⟩ : ConcreteQD) ∈ t := by
      rcases hodd with ⟨⟨a0, b0⟩, hx0, rfl, ha0⟩
      rcases ha0 with rfl | rfl | rfl | rfl
      · exact absurd hx0 h15.1
      · exact Or.inl hx0
      · exact absurd hx0 h15.2
      · exact Or.inr hx0
    have h31 : (⟨3, 1⟩ : ConcreteQD) ∈ t := by
      rcases h37 with h | h
      · exact h
      · have h3 : (⟨7, 1⟩ : ConcreteQD) * ⟨7, 1⟩ * ⟨7, 1⟩ = ⟨3, 1⟩ := by decide
        exact h3 ▸ htmul _ (htmul _ h _ h) _ h
    have h40 : (⟨4, 0⟩ : ConcreteQD) ∈ t :=
      (show (⟨3, 1⟩ : ConcreteQD) * ⟨3, 1⟩ = ⟨4, 0⟩ by decide) ▸ htmul _ h31 _ h31
    have h71 : (⟨7, 1⟩ : ConcreteQD) ∈ t :=
      (show (⟨4, 0⟩ : ConcreteQD) * ⟨3, 1⟩ = ⟨7, 1⟩ by decide) ▸ htmul _ h40 _ h31
    have hA3 : sA3 ⊆ t := by
      intro x hx
      simp only [sA3, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ht1
      · exact h31
      · exact h40
      · exact h71
    have hEq : t = sA3 := by
      apply Finset.Subset.antisymm _ hA3
      intro x hx
      have hmem := hsub hx
      simp only [sG2, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · exact absurd hx h15.1
      · exfalso
        exact h15.2 ((show (⟨2, 0⟩ : ConcreteQD) * ⟨3, 1⟩ = ⟨5, 1⟩ by decide) ▸ htmul _ hx _ h31)
      · decide
      · decide
      · exact absurd hx h15.2
      · exfalso
        exact h15.1 ((show (⟨6, 0⟩ : ConcreteQD) * ⟨3, 1⟩ = ⟨1, 1⟩ by decide) ▸ htmul _ hx _ h31)
      · decide
    rw [hEq]; simp [allConcreteQDSubgroupSets]

private lemma concreteQD_subgroup_mem_list (H : Subgroup ConcreteQD) :
    ∃ s ∈ allConcreteQDSubgroupSets, (H : Set ConcreteQD) = (s : Set ConcreteQD) := by
  classical
  let s : Finset ConcreteQD := Finset.univ.filter (· ∈ H)
  have hs_eq : (H : Set ConcreteQD) = (s : Set ConcreteQD) := by
    ext x
    simp [s]
  have h1 : (1 : ConcreteQD) ∈ s := by simp [s, H.one_mem]
  have hmul : ∀ x ∈ s, ∀ y ∈ s, x * y ∈ s := by
    intro x hx y hy
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
    exact H.mul_mem hx hy
  have hclassify : ∀ t : Finset ConcreteQD,
      (1 : ConcreteQD) ∈ t → (∀ x ∈ t, ∀ y ∈ t, x * y ∈ t) →
      t ∈ allConcreteQDSubgroupSets := by
    intro t ht1 htmul
    by_cases h10 : (⟨1, 0⟩ : ConcreteQD) ∈ t
    · have hG1 : sG1 ⊆ t := by
        intro x hx
        have hp (k : ℕ) : (⟨(k : ZMod 8), 0⟩ : ConcreteQD) ∈ t := by
          rw [← concreteQD_pow_sigma k]
          induction k with
          | zero => simpa using ht1
          | succ k ih => rw [pow_succ]; exact htmul _ ih _ h10
        simp only [sG1, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hp 0
        · exact hp 1
        · exact hp 2
        · exact hp 3
        · exact hp 4
        · exact hp 5
        · exact hp 6
        · exact hp 7
      by_cases hother : ∃ x ∈ t, x.b = 1
      · rcases hother with ⟨⟨a0, b0⟩, hx0, rfl⟩
        have huniv : t = Finset.univ := by
          ext ⟨a, b⟩
          simp only [Finset.mem_univ, iff_true]
          rcases zmod2_cases b with rfl | rfl
          · exact hG1 (by
              rcases zmod8_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          · have hdiff : (⟨a - a0, 0⟩ : ConcreteQD) ∈ t :=
              hG1 (by generalize a - a0 = d
                      rcases zmod8_cases d with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                        decide)
            have hprod : (⟨a - a0, 0⟩ : ConcreteQD) * ⟨a0, 1⟩ = ⟨a, 1⟩ := by
              apply ConcreteQD.ext
              · rw [concreteQD_mul_a]; simp
              · rw [concreteQD_mul_b]; simp
            rw [← hprod]
            exact htmul _ hdiff _ hx0
        rw [huniv]; simp [allConcreteQDSubgroupSets]
      · have hEq : t = sG1 := by
          apply Finset.Subset.antisymm _ hG1
          intro ⟨a, b⟩ hx
          rcases zmod2_cases b with rfl | rfl
          · rcases zmod8_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          · exact absurd ⟨⟨a, 1⟩, hx, rfl⟩ hother
        rw [hEq]; simp [allConcreteQDSubgroupSets]
    · have h30 : (⟨3, 0⟩ : ConcreteQD) ∉ t := fun h ↦ by
        have h3 : (⟨3, 0⟩ : ConcreteQD) * ⟨3, 0⟩ * ⟨3, 0⟩ = ⟨1, 0⟩ := by decide
        exact h10 (h3 ▸ htmul _ (htmul _ h _ h) _ h)
      have h50 : (⟨5, 0⟩ : ConcreteQD) ∉ t := fun h ↦ by
        have h5 : (⟨5, 0⟩ : ConcreteQD) * ⟨5, 0⟩ * ⟨5, 0⟩ * ⟨5, 0⟩ * ⟨5, 0⟩ = ⟨1, 0⟩ := by decide
        exact h10 (h5 ▸ htmul _ (htmul _ (htmul _ (htmul _ h _ h) _ h) _ h) _ h)
      have h70 : (⟨7, 0⟩ : ConcreteQD) ∉ t := fun h ↦ by
        have h2 := htmul _ h _ h
        have h4 := htmul _ h2 _ h2
        have h6 := htmul _ h4 _ h2
        have h7 : ((⟨7, 0⟩ : ConcreteQD) * ⟨7, 0⟩ * (⟨7, 0⟩ * ⟨7, 0⟩) *
            (⟨7, 0⟩ * ⟨7, 0⟩)) * ⟨7, 0⟩ = ⟨1, 0⟩ := by decide
        exact h10 (h7 ▸ htmul _ h6 _ h)
      by_cases hex : ∃ x ∈ t, x.b = 1 ∧ (x.a = 1 ∨ x.a = 3 ∨ x.a = 5 ∨ x.a = 7)
      · rcases hex with ⟨⟨a0, b0⟩, hx0, rfl, hodd⟩
        have hsubG2 : t ⊆ sG2 := by
          intro ⟨a, b⟩ hx
          rcases zmod2_cases b with rfl | rfl
          · rcases zmod8_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · decide
            · exact absurd hx h10
            · decide
            · exact absurd hx h30
            · decide
            · exact absurd hx h50
            · decide
            · exact absurd hx h70
          · rcases zmod8_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exfalso
              have hp := htmul _ hx0 _ hx
              rcases hodd with rfl | rfl | rfl | rfl
              · exact h10 hp
              · exact h30 hp
              · exact h50 hp
              · exact h70 hp
            · decide
            · exfalso
              have hp := htmul _ hx0 _ hx
              rcases hodd with rfl | rfl | rfl | rfl
              · exact h70 hp
              · exact h10 hp
              · exact h30 hp
              · exact h50 hp
            · decide
            · exfalso
              have hp := htmul _ hx0 _ hx
              rcases hodd with rfl | rfl | rfl | rfl
              · exact h50 hp
              · exact h70 hp
              · exact h10 hp
              · exact h30 hp
            · decide
            · exfalso
              have hp := htmul _ hx0 _ hx
              rcases hodd with rfl | rfl | rfl | rfl
              · exact h30 hp
              · exact h50 hp
              · exact h70 hp
              · exact h10 hp
            · decide
        exact subset_sG2_classify t hsubG2 ht1 htmul ⟨⟨a0, 1⟩, hx0, rfl, hodd⟩
      · have hsubG0 : t ⊆ sG0 := by
          intro ⟨a, b⟩ hx
          rcases zmod2_cases b with rfl | rfl
          · rcases zmod8_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · decide
            · exact absurd hx h10
            · decide
            · exact absurd hx h30
            · decide
            · exact absurd hx h50
            · decide
            · exact absurd hx h70
          · rcases zmod8_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · decide
            · exact absurd ⟨⟨1, 1⟩, hx, rfl, by decide⟩ hex
            · decide
            · exact absurd ⟨⟨3, 1⟩, hx, rfl, by decide⟩ hex
            · decide
            · exact absurd ⟨⟨5, 1⟩, hx, rfl, by decide⟩ hex
            · decide
            · exact absurd ⟨⟨7, 1⟩, hx, rfl, by decide⟩ hex
        exact subset_sG0_classify t hsubG0 ht1 htmul
  exact ⟨s, hclassify s h1 hmul, hs_eq⟩

/-- Complete lattice verification for Figure 2 (`main.tex:1123-1173`): the 15 vertices
`⊤, G₀, G₁, G₂, A₀, H₀, A₁, A₂, A₃, H₁, A₄, A₅, H₂, H₃, ⊥` are pairwise distinct and exhaust
every subgroup of `QD`. -/
theorem df_2_5_11_complete_lattice :
    ([⊤, qdG₀, qdG₁, qdG₂, df2511Groups 0, qdH₀, df2511Groups 1, df2511Groups 2,
      df2511Groups 3, qdH₁, df2511Groups 4, df2511Groups 5, qdH₂, qdH₃, ⊥] :
        List (Subgroup QD)).Nodup ∧
    ∀ H : Subgroup QD, H ∈ ([⊤, qdG₀, qdG₁, qdG₂, df2511Groups 0, qdH₀, df2511Groups 1,
      df2511Groups 2, df2511Groups 3, qdH₁, df2511Groups 4, df2511Groups 5, qdH₂, qdH₃, ⊥] :
        List (Subgroup QD)) := by
  let L : List (Subgroup QD) :=
    [⊤, qdG₀, qdG₁, qdG₂, df2511Groups 0, qdH₀, df2511Groups 1, df2511Groups 2,
      df2511Groups 3, qdH₁, df2511Groups 4, df2511Groups 5, qdH₂, qdH₃, ⊥]
  have hmap_top : (⊤ : Subgroup QD).map qdEquivConcrete.toMonoidHom =
      mkConcreteQDSubgroup Finset.univ (by decide) (by decide) (by decide) := by
    ext x
    constructor
    · intro _; exact Finset.mem_univ x
    · intro _
      exact ⟨qdEquivConcrete.symm x, Subgroup.mem_top _, qdEquivConcrete.apply_symm_apply x⟩
  have hmap_sets : L.map (fun H ↦ (H.map qdEquivConcrete.toMonoidHom : Set ConcreteQD)) =
      allConcreteQDSubgroupSets.map (fun s : Finset ConcreteQD ↦ (s : Set ConcreteQD)) := by
    simp only [L, allConcreteQDSubgroupSets, List.map_cons, List.map_nil, hmap_top, map_qdG0,
      map_qdG1, map_qdG2, map_A0, map_qdH0, map_A1, map_A2, map_A3, map_qdH1, map_A4, map_A5,
      map_qdH2, map_qdH3, map_bot_qd, mkConcreteQDSubgroup]
    rfl
  constructor
  · have hnodup_fin : allConcreteQDSubgroupSets.Nodup := by decide
    have hnodup_set :
        (allConcreteQDSubgroupSets.map (fun s : Finset ConcreteQD ↦
          (s : Set ConcreteQD))).Nodup :=
      List.Nodup.map (fun _ _ h ↦ Finset.coe_injective h) hnodup_fin
    rw [← hmap_sets] at hnodup_set
    exact List.Nodup.of_map _ hnodup_set
  · intro H
    rcases concreteQD_subgroup_mem_list (H.map qdEquivConcrete.toMonoidHom) with ⟨s, hs, hEq⟩
    have hmem_set : (H.map qdEquivConcrete.toMonoidHom : Set ConcreteQD) ∈
        L.map (fun K ↦ (K.map qdEquivConcrete.toMonoidHom : Set ConcreteQD)) := by
      rw [hmap_sets, hEq]
      exact List.mem_map_of_mem (f := fun t : Finset ConcreteQD ↦ (t : Set ConcreteQD)) hs
    rcases List.mem_map.mp hmem_set with ⟨K, hK, hKEq⟩
    have hmapEq : K.map qdEquivConcrete.toMonoidHom = H.map qdEquivConcrete.toMonoidHom :=
      SetLike.coe_injective hKEq
    have hKH : K = H := (subgroupOrderIsoOfMulEquiv qdEquivConcrete).injective hmapEq
    exact hKH ▸ hK

end

end Papers.arxiv_2606_02588
