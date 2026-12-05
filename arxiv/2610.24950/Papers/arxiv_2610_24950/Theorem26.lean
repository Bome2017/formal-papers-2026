module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai-Silviu Lazorec, "On the strong
   domination relation of order sequences for some group extensions", arXiv:2610.24950v1,
   https://arxiv.org/abs/2610.24950v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Order.OrderSequence
public import PaperLib.GroupTheory.Order.OrderType
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.FieldTheory.Finite.Basic

/-!
# Theorem 2.6: Frobenius Group of Order $56$ Extended by $C_{3^s}$

This module formalizes Theorem 2.6(i)–(iii) and the small-group table ($s = 1, 2, 3$) of
Mihai-Silviu Lazorec, *On the strong domination relation of order sequences for some group
extensions* (`arXiv:2610.24950`, Section 2):

* Construction of the Frobenius group $G = \mathbb{F}_8 \rtimes \mathbb{F}_8^\times$ of order $56$
  (`Theorem26G`) with order type $o_G(1) = 1$, $o_G(2) = 7$, $o_G(7) = 48$ (`natCard_theorem26G`,
  `orderType_theorem26G`).
* Action of $H = C_{3^s}$ (`Theorem26H s`) on $G$ via powers of the Frobenius automorphism
  $f(x) = x^2$ of $\mathbb{F}_8$ (`theorem26_i`, `theorem26_ii`), with kernel
  $\ker \varphi = \langle h^3 \rangle$ of order $3^{s-1}$ and centralizer $C_G(h) \cong C_2$.
* Exact order types of $G \times H$ and $K = G \rtimes_\varphi H$ for $s \ge 2$, weak domination
  `Group.osDominates (G × H) K`, element counts $|M_6(G \times H)| = 7(3^s - 1) < 7(3^{s+1} - 1) =
  |M_6(K)|$, and failure of strong domination `¬ Group.osStronglyDominates (G × H) K`
  (`theorem26_iii`).
* Explicit small-group table specializations for $s = 1, 2, 3$ (`theorem26_table_s1`,
  `theorem26_table_s2`, `theorem26_table_s3`).

## Main declarations

* `F8`, `Theorem26A`, `Theorem26B`, `theorem26Psi`, `Theorem26G`, `natCard_theorem26G`,
  `orderType_theorem26G`: the Frobenius group $G = \mathbb{F}_8 \rtimes \mathbb{F}_8^\times$ of
  order $56$ and its order type $(1, 1), (2, 7), (7, 48)$.
* `frobF8`, `Theorem26H`, `theorem26Gen`, `theorem26Phi`, `Theorem26K`, `theorem26_i`,
  `theorem26_ii`: the Frobenius automorphism action of $H = C_{3^s}$ on $G$ and its kernel
  $\ker \varphi = \langle h^3 \rangle$ of order $3^{s-1}$.
* `theorem26_iii`, `theorem26_table_s1`, `theorem26_table_s2`, `theorem26_table_s3`: exact order
  types of $G \times H$ and $K$, weak domination, $|M_6(G \times H)| < |M_6(K)|$, failure of
  strong domination for $s \ge 2$, and small-group table entries for $s = 1, 2, 3$.
-/

@[expose] public section

namespace Papers.arxiv_2610_24950

/-! ### 1. The Frobenius Group $G = \mathbb{F}_8 \rtimes \mathbb{F}_8^\times$ of Order $56$ -/

/-- The finite field $\mathbb{F}_8 = \mathrm{GaloisField}\,2\,3$. -/
abbrev F8 := GaloisField 2 3

/-- The additive group $A \cong C_2^3$ of $\mathbb{F}_8$, written multiplicatively. -/
abbrev Theorem26A := Multiplicative F8

/-- The multiplicative group $B = \mathbb{F}_8^\times \cong C_7$. -/
abbrev Theorem26B := F8ˣ

/-- The conjugation action $\psi : \mathbb{F}_8^\times \to^* \mathrm{Aut}(A)$ given by
$\psi(b)(\mathrm{ofAdd}\,a) = \mathrm{ofAdd}(b \cdot a)$. -/
noncomputable def theorem26Psi : Theorem26B →* MulAut Theorem26A where
  toFun b :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((b : F8) * Multiplicative.toAdd x)
      invFun := fun x ↦ Multiplicative.ofAdd ((b⁻¹ : F8) * Multiplicative.toAdd x)
      left_inv := fun x ↦ by apply Multiplicative.toAdd.injective; simp
      right_inv := fun x ↦ by apply Multiplicative.toAdd.injective; simp
      map_mul' := fun x y ↦ by apply Multiplicative.toAdd.injective; simp [mul_add] }
  map_one' := by ext x; simp
  map_mul' b₁ b₂ := by ext x; simp [mul_assoc]

@[simp]
theorem theorem26Psi_apply (b : Theorem26B) (a : F8) :
    theorem26Psi b (Multiplicative.ofAdd a) = Multiplicative.ofAdd ((b : F8) * a) := rfl

/-- The Frobenius group $G = A \rtimes_\psi B \cong C_2^3 \rtimes C_7$ of order $56$. -/
abbrev Theorem26G := Theorem26A ⋊[theorem26Psi] Theorem26B

instance instFiniteTheorem26G : Finite Theorem26G :=
  Finite.of_equiv (Theorem26A × Theorem26B)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun g ↦ (g.left, g.right), fun _ ↦ rfl, fun g ↦ by cases g; rfl⟩

/-- $|\mathbb{F}_8| = 8$. -/
theorem natCard_f8 : Nat.card F8 = 8 := by rw [GaloisField.card 2 3 (by decide)]; norm_num

/-- $|A| = 8$. -/
theorem natCard_theorem26A : Nat.card Theorem26A = 8 := by
  rw [Nat.card_congr Multiplicative.toAdd, natCard_f8]

/-- $|B| = 7$. -/
theorem natCard_theorem26B : Nat.card Theorem26B = 7 := by
  classical
  let _ := Fintype.ofFinite F8
  rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, natCard_f8]

/-- $|G| = 56$. -/
theorem natCard_theorem26G : Nat.card Theorem26G = 56 := by
  let e : Theorem26G ≃ Theorem26A × Theorem26B :=
    ⟨fun g ↦ (g.left, g.right), fun p ↦ ⟨p.1, p.2⟩,
      fun g ↦ by cases g; rfl, fun p ↦ by cases p; rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, natCard_theorem26A, natCard_theorem26B]

private lemma theorem26A_sq_eq_one (a : Theorem26A) : a ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one, two_nsmul]; exact CharTwo.add_self_eq_zero _

private lemma f8_pow_eight (x : F8) : x ^ 8 = x := by
  let _ := Fintype.ofFinite F8
  have h := FiniteField.pow_card x; rwa [← Nat.card_eq_fintype_card, natCard_f8] at h

private lemma theorem26B_pow_seven (b : Theorem26B) : b ^ 7 = 1 :=
  (congrArg (b ^ ·) natCard_theorem26B.symm).trans pow_card_eq_one'

private lemma f8_unit_pow_seven (b : Theorem26B) : (b : F8) ^ 7 = 1 := by
  simpa using congrArg (fun u : Theorem26B ↦ (u : F8)) (theorem26B_pow_seven b)

private lemma theorem26G_pow_formula (a : Theorem26A) (b : Theorem26B) (n : ℕ) :
    (⟨a, b⟩ : Theorem26G) ^ n =
      ⟨Multiplicative.ofAdd ((∑ i ∈ Finset.range n, (b : F8) ^ i) * Multiplicative.toAdd a),
        b ^ n⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]; refine SemidirectProduct.ext ?_ (by simp [pow_succ])
    apply Multiplicative.toAdd.injective
    have hpsi : Multiplicative.toAdd (theorem26Psi (b ^ k) a) =
        (b : F8) ^ k * Multiplicative.toAdd a := by
      change ((b ^ k : Theorem26B) : F8) * Multiplicative.toAdd a = _
      rw [Units.val_pow_eq_pow_val]
    simp only [SemidirectProduct.mul_left, toAdd_mul, toAdd_ofAdd, hpsi,
      Finset.sum_range_succ, add_mul]

private lemma orderOf_theorem26G_of_right_eq_one [DecidableEq Theorem26A] (a : Theorem26A) :
    orderOf (⟨a, 1⟩ : Theorem26G) = if a = 1 then 1 else 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases ha : a = 1
  · subst ha; have h1 : (⟨1, 1⟩ : Theorem26G) = 1 := rfl; rw [ite_eq_left rfl, h1, orderOf_one]
  · rw [ite_eq_right ha]
    refine orderOf_eq_prime ?_ fun h1 ↦ ha (congrArg SemidirectProduct.left h1)
    rw [sq]; refine SemidirectProduct.ext ?_ (by simp); simpa [sq] using theorem26A_sq_eq_one a

private lemma orderOf_theorem26G_of_right_ne_one (a : Theorem26A) {b : Theorem26B} (hb : b ≠ 1) :
    orderOf (⟨a, b⟩ : Theorem26G) = 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine orderOf_eq_prime ?_ fun h1 ↦ hb (congrArg SemidirectProduct.right h1)
  rw [theorem26G_pow_formula, theorem26B_pow_seven]; refine SemidirectProduct.ext ?_ rfl
  have hb1 : (b : F8) - 1 ≠ 0 := sub_ne_zero.mpr (Units.ext_iff.not.mp hb)
  have hgeom : ((b : F8) - 1) * ∑ i ∈ Finset.range 7, (b : F8) ^ i = 0 := by
    rw [mul_geom_sum, f8_unit_pow_seven, sub_self]
  simp [(mul_eq_zero.mp hgeom).resolve_left hb1]

/-- The order type of $G = A \rtimes_\psi B$: $o_G(1) = 1$, $o_G(2) = 7$, $o_G(7) = 48$, and
$o_G(d) = 0$ otherwise. -/
theorem orderType_theorem26G (d : ℕ) :
    Monoid.orderType Theorem26G d =
      if d = 1 then 1 else if d = 2 then 7 else if d = 7 then 48 else 0 := by
  classical
  let _ := Fintype.ofFinite Theorem26A
  let _ := Fintype.ofFinite Theorem26B
  let _ := Fintype.ofFinite Theorem26G
  have hcardA : (Finset.univ : Finset Theorem26A).card = 8 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_theorem26A]
  have hcardB : (Finset.univ : Finset Theorem26B).card = 7 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_theorem26B]
  let e : Monoid.orderSlice d Theorem26G ≃
      {p : Theorem26A × Theorem26B // orderOf (⟨p.1, p.2⟩ : Theorem26G) = d} :=
    ⟨fun g ↦ ⟨(g.1.left, g.1.right), g.2⟩, fun p ↦ ⟨⟨p.1.1, p.1.2⟩, p.2⟩,
      fun g ↦ by rcases g with ⟨⟨_, _⟩, _⟩; rfl, fun _ ↦ rfl⟩
  rw [Monoid.orderType_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hord : ∀ p : Theorem26A × Theorem26B, orderOf (⟨p.1, p.2⟩ : Theorem26G) =
      if p.2 = 1 then (if p.1 = 1 then 1 else 2) else 7 := fun p ↦ by
    split_ifs with hb ha
    · rw [hb, ha]; exact (orderOf_theorem26G_of_right_eq_one 1).trans (ite_eq_left rfl)
    · rw [hb]; exact (orderOf_theorem26G_of_right_eq_one p.1).trans (ite_eq_right ha)
    · exact orderOf_theorem26G_of_right_ne_one p.1 hb
  simp_rw [hord]
  by_cases hd1 : d = 1
  · subst hd1; have hf : (Finset.univ.filter fun p : Theorem26A × Theorem26B ↦
        (if p.2 = 1 then (if p.1 = 1 then (1 : ℕ) else 2) else 7) = 1) = {(1, 1)} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Prod.ext_iff]; split_ifs <;> simp_all
    rw [hf, Finset.card_singleton]; simp
  rw [ite_eq_right hd1]; by_cases hd2 : d = 2
  · subst hd2; have hf : (Finset.univ.filter fun p : Theorem26A × Theorem26B ↦
        (if p.2 = 1 then (if p.1 = 1 then (1 : ℕ) else 2) else 7) = 2) =
        ((Finset.univ : Finset Theorem26A).erase 1) ×ˢ {(1 : Theorem26B)} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_erase, Finset.mem_singleton]; split_ifs <;> simp_all
    rw [hf, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_singleton, hcardA]; simp
  rw [ite_eq_right hd2]; by_cases hd7 : d = 7
  · subst hd7; have hf : (Finset.univ.filter fun p : Theorem26A × Theorem26B ↦
        (if p.2 = 1 then (if p.1 = 1 then (1 : ℕ) else 2) else 7) = 7) =
        (Finset.univ : Finset Theorem26A) ×ˢ ((Finset.univ : Finset Theorem26B).erase 1) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_erase]; split_ifs <;> simp_all
    rw [hf, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), hcardA, hcardB]; simp
  rw [ite_eq_right hd7]; have hf : (Finset.univ.filter fun p : Theorem26A × Theorem26B ↦
      (if p.2 = 1 then (if p.1 = 1 then (1 : ℕ) else 2) else 7) = d) = ∅ := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]; split_ifs <;> omega
  rw [hf, Finset.card_empty]

/-! ### 2. Frobenius Automorphism $f$ of $\mathbb{F}_8$ and Theorem 2.6(i)–(ii) -/

/-- The Frobenius automorphism $f(x) = x^2$ of $\mathbb{F}_8$. -/
noncomputable def frobF8 : F8 ≃+* F8 := frobeniusEquiv F8 2

theorem frobF8_apply (x : F8) : frobF8 x = x ^ 2 := rfl

theorem frobF8_pow_apply (t : ℕ) (x : F8) : (frobF8 ^ t) x = x ^ (2 ^ t) := by
  change (frobeniusEquiv F8 2 ^ t) x = x ^ 2 ^ t
  rw [← iterateFrobeniusEquiv_eq_pow, iterateFrobeniusEquiv_def]

/-- $f^3 = \mathrm{id}_{\mathbb{F}_8}$. -/
theorem frobF8_cube : frobF8 ^ 3 = 1 := by
  ext x; rw [frobF8_pow_apply]; exact f8_pow_eight x

private lemma frobF8_ne_one : frobF8 ≠ 1 := by
  classical
  intro h
  have hroots : ∀ x : F8, x * (x - 1) = 0 := fun x ↦ by
    have hx : x ^ 2 = x := DFunLike.congr_fun h x
    calc x * (x - 1) = x ^ 2 - x := by ring
      _ = 0 := sub_eq_zero.mpr hx
  have hle : Nat.card F8 ≤ 2 := by
    let _ := Fintype.ofFinite F8
    have hsub : (Finset.univ : Finset F8) ⊆ {0, 1} := fun x _ ↦ by
      rcases mul_eq_zero.mp (hroots x) with rfl | h1
      · simp
      · simp [sub_eq_zero.mp h1]
    have hc := Finset.card_le_card hsub
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hc; exact hc.trans Finset.card_le_two
  rw [natCard_f8] at hle; omega

/-- The Frobenius automorphism $f$ of $\mathbb{F}_8$ has order $3$. -/
theorem orderOf_frobF8 : orderOf frobF8 = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime frobF8_cube frobF8_ne_one

/-- The automorphism of $G = A \rtimes_\psi B$ acting by $(a, b) \mapsto (f(a), f(b))$. -/
noncomputable def frobAutG : MulAut Theorem26G where
  toFun g :=
    ⟨Multiplicative.ofAdd (frobF8 (Multiplicative.toAdd g.left)),
      Units.mapEquiv frobF8.toMulEquiv g.right⟩
  invFun g :=
    ⟨Multiplicative.ofAdd (frobF8.symm (Multiplicative.toAdd g.left)),
      Units.mapEquiv frobF8.symm.toMulEquiv g.right⟩
  left_inv g := by
    cases g; refine SemidirectProduct.ext ?_ ?_
    · apply Multiplicative.toAdd.injective; simp
    · ext; simp
  right_inv g := by
    cases g; refine SemidirectProduct.ext ?_ ?_
    · apply Multiplicative.toAdd.injective; simp
    · ext; simp
  map_mul' g₁ g₂ := by
    refine SemidirectProduct.ext ?_ (map_mul (Units.mapEquiv frobF8.toMulEquiv) g₁.right g₂.right)
    apply Multiplicative.toAdd.injective
    have hpsi : Multiplicative.toAdd (theorem26Psi g₁.right g₂.left) =
        (g₁.right : F8) * Multiplicative.toAdd g₂.left := rfl
    have hpsi' : Multiplicative.toAdd
        (theorem26Psi ((Units.mapEquiv frobF8.toMulEquiv) g₁.right)
          (Multiplicative.ofAdd (frobF8 (Multiplicative.toAdd g₂.left)))) =
        frobF8 (g₁.right : F8) * frobF8 (Multiplicative.toAdd g₂.left) := rfl
    simp only [SemidirectProduct.mul_left, toAdd_mul, hpsi, hpsi', map_add, map_mul]; rfl

private lemma frobAutG_pow_apply (t : ℕ) (a : Theorem26A) (b : Theorem26B) :
    (frobAutG ^ t) ⟨a, b⟩ =
      ⟨Multiplicative.ofAdd ((frobF8 ^ t) (Multiplicative.toAdd a)),
        Units.mapEquiv (frobF8 ^ t).toMulEquiv b⟩ := by
  induction t generalizing a b with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, ih, pow_succ']
    refine SemidirectProduct.ext ?_ (Units.ext ?_)
    · apply Multiplicative.toAdd.injective
      simp only [frobAutG, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd]; rfl
    · simp only [frobAutG, MulEquiv.coe_mk, Equiv.coe_fn_mk, Units.coe_mapEquiv]; rfl

/-- `frobAutG ^ 3 = 1`. -/
theorem frobAutG_cube : frobAutG ^ 3 = 1 := by
  refine MulEquiv.ext fun g ↦ ?_
  cases g; rw [frobAutG_pow_apply]
  refine SemidirectProduct.ext ?_ (Units.ext ?_) <;> simp [frobF8_cube]

private lemma frobAutG_ne_one : frobAutG ≠ 1 := by
  intro h; apply frobF8_ne_one; ext x
  have hx := congrArg (fun g : Theorem26G ↦ Multiplicative.toAdd g.left)
    (DFunLike.congr_fun h ⟨Multiplicative.ofAdd x, 1⟩)
  simpa [frobAutG] using hx

/-- `orderOf frobAutG = 3`. -/
theorem orderOf_frobAutG : orderOf frobAutG = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime frobAutG_cube frobAutG_ne_one

/-- For each $t \in \mathbb{N}$, the automorphism $\varphi_{h^t} \in \mathrm{Aut}(G)$ sending
$(a, b) \mapsto (f^t(a), f^t(b))$. -/
noncomputable def theorem26PhiAuto (t : ℕ) : MulAut Theorem26G := frobAutG ^ t

theorem theorem26PhiAuto_apply (t : ℕ) (a : Theorem26A) (b : Theorem26B) :
    theorem26PhiAuto t ⟨a, b⟩ =
      ⟨Multiplicative.ofAdd ((frobF8 ^ t) (Multiplicative.toAdd a)),
        Units.mapEquiv (frobF8 ^ t).toMulEquiv b⟩ :=
  frobAutG_pow_apply t a b

/-- The cyclic group $H = \langle h \rangle \cong C_{3^s}$ (`Multiplicative (ZMod (3 ^ s))`). -/
abbrev Theorem26H (s : ℕ) := Multiplicative (ZMod (3 ^ s))

/-- The canonical generator $h = \mathrm{ofAdd}\,1$ of
$H = \mathrm{Multiplicative}(\mathbb{Z}/3^s\mathbb{Z})$. -/
def theorem26Gen (s : ℕ) : Theorem26H s := Multiplicative.ofAdd (1 : ZMod (3 ^ s))

/-- **Theorem 2.6(i)**: For each $t \in \{0, 1, \ldots, 3^s - 1\}$, the map
$\varphi_{h^t}(a, b) = (f^t(a), f^t(b))$ defines an automorphism in $\mathrm{Aut}(G)$. -/
theorem theorem26_i (s t : ℕ) (_ht : t < 3 ^ s) :
    ∃ α : MulAut Theorem26G, ∀ (a : Theorem26A) (b : Theorem26B),
      α ⟨a, b⟩ =
        ⟨Multiplicative.ofAdd ((frobF8 ^ t) (Multiplicative.toAdd a)),
          Units.mapEquiv (frobF8 ^ t).toMulEquiv b⟩ :=
  ⟨theorem26PhiAuto t, theorem26PhiAuto_apply t⟩

private lemma frobAutG_pow_mod_three (n : ℕ) :
    frobAutG ^ (n % 3) = frobAutG ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 3]
  rw [pow_add, pow_mul, frobAutG_cube, one_pow, one_mul]

private lemma pow_three_eq_three_mul {s : ℕ} (hs : 1 ≤ s) : 3 ^ s = 3 * 3 ^ (s - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ']

/-- The group homomorphism $\varphi : H \to^* \mathrm{Aut}(G)$ sending
$h^t \mapsto \varphi_{h^t}$. -/
noncomputable def theorem26Phi (s : ℕ) : Theorem26H s →* MulAut Theorem26G where
  toFun u := theorem26PhiAuto (Multiplicative.toAdd u).val
  map_one' := by simp [theorem26PhiAuto]
  map_mul' u₁ u₂ := by
    simp only [theorem26PhiAuto, toAdd_mul, ZMod.val_add, ← pow_add]
    rcases eq_or_ne s 0 with rfl | hs0
    · have h0 : ∀ a : ZMod (3 ^ 0), a.val = 0 := fun a ↦ by have := ZMod.val_lt a; omega
      simp [h0]
    · rw [← frobAutG_pow_mod_three, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 hs0),
        frobAutG_pow_mod_three]

theorem theorem26Phi_apply_gen_pow {s : ℕ} (hs : 1 ≤ s) (t : ℕ) :
    theorem26Phi s (theorem26Gen s ^ t) = theorem26PhiAuto t := by
  simp only [theorem26Phi, theorem26PhiAuto, theorem26Gen, MonoidHom.coe_mk, OneHom.coe_mk,
    ← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.val_natCast]
  rw [← frobAutG_pow_mod_three, Nat.mod_mod_of_dvd t (dvd_pow_self 3 (by omega)),
    frobAutG_pow_mod_three]

/-- Characterization of $\ker \varphi$:
$u \in \ker \varphi \iff 3 \mid (\mathrm{toAdd}\,u).\mathrm{val}$. -/
theorem mem_ker_theorem26Phi_iff {s : ℕ} (u : Theorem26H s) :
    u ∈ (theorem26Phi s).ker ↔ 3 ∣ (Multiplicative.toAdd u).val := by
  rw [MonoidHom.mem_ker]
  simp only [theorem26Phi, theorem26PhiAuto, MonoidHom.coe_mk, OneHom.coe_mk,
    ← orderOf_dvd_iff_pow_eq_one, orderOf_frobAutG]

private noncomputable def kerMulEquivPred {s : ℕ} (hs : 1 ≤ s) :
    (theorem26Phi s).ker ≃* Theorem26H (s - 1) where
  toFun u := Multiplicative.ofAdd (((Multiplicative.toAdd u.1).val / 3 : ℕ) :
    ZMod (3 ^ (s - 1)))
  invFun v :=
    ⟨Multiplicative.ofAdd ((3 * (Multiplicative.toAdd v).val : ℕ) : ZMod (3 ^ s)), by
      have hpow := pow_three_eq_three_mul hs
      rw [mem_ker_theorem26Phi_iff, toAdd_ofAdd, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by have := ZMod.val_lt (Multiplicative.toAdd v); omega)]
      exact dvd_mul_right 3 _⟩
  left_inv u := by
    ext; apply Multiplicative.toAdd.injective
    have hpow := pow_three_eq_three_mul hs
    have hdvd := (mem_ker_theorem26Phi_iff u.1).mp u.2
    have hu := ZMod.val_lt (Multiplicative.toAdd u.1)
    simp only [toAdd_ofAdd, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega :
      (Multiplicative.toAdd u.1).val / 3 < 3 ^ (s - 1)), Nat.mul_div_cancel' hdvd,
      ZMod.natCast_zmod_val]
  right_inv v := by
    apply Multiplicative.toAdd.injective
    have hpow := pow_three_eq_three_mul hs
    have hv := ZMod.val_lt (Multiplicative.toAdd v)
    simp only [toAdd_ofAdd, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega :
      3 * (Multiplicative.toAdd v).val < 3 ^ s),
      Nat.mul_div_right _ (by decide : 0 < 3), ZMod.natCast_zmod_val]
  map_mul' u₁ u₂ := by
    apply Multiplicative.toAdd.injective
    have hpow := pow_three_eq_three_mul hs
    obtain ⟨q₁, hq₁⟩ := (mem_ker_theorem26Phi_iff u₁.1).mp u₁.2
    obtain ⟨q₂, hq₂⟩ := (mem_ker_theorem26Phi_iff u₂.1).mp u₂.2
    simp only [Subgroup.coe_mul, toAdd_mul, ZMod.val_add, toAdd_ofAdd, ← Nat.cast_add]
    rw [ZMod.natCast_eq_natCast_iff' _ _ (3 ^ (s - 1))]
    have hmod_eq := congrArg
      (fun n : ℕ ↦ ((Multiplicative.toAdd u₁.1).val + (Multiplicative.toAdd u₂.1).val) % n / 3 %
        3 ^ (s - 1)) hpow
    rw [hmod_eq, hq₁, hq₂, ← mul_add, Nat.mul_mod_mul_left,
      Nat.mul_div_right _ (by decide : 0 < 3),
      Nat.mul_div_right _ (by decide : 0 < 3),
      Nat.mul_div_right _ (by decide : 0 < 3), Nat.mod_mod]

/-- Cardinality of $\ker \varphi$ for $s \ge 1$: $|\ker \varphi| = 3^{s-1}$. -/
theorem natCard_ker_theorem26Phi {s : ℕ} (hs : 1 ≤ s) :
    Nat.card (theorem26Phi s).ker = 3 ^ (s - 1) := by
  rw [Nat.card_congr (kerMulEquivPred hs).toEquiv, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]

/-- **Theorem 2.6(ii)**: $\varphi : H \to^* \mathrm{Aut}(G)$ is a group homomorphism agreeing
with $\varphi_{h^t}$ on $h^t$, with kernel
$\ker \varphi = \{u \in H \mid 3 \mid (\mathrm{toAdd}\,u).\mathrm{val}\}$
of cardinality $3^{s-1}$. -/
theorem theorem26_ii {s : ℕ} (hs : 1 ≤ s) :
    (∀ t : ℕ, theorem26Phi s (theorem26Gen s ^ t) = theorem26PhiAuto t) ∧
    (∀ u : Theorem26H s, u ∈ (theorem26Phi s).ker ↔ 3 ∣ (Multiplicative.toAdd u).val) ∧
    Nat.card (theorem26Phi s).ker = 3 ^ (s - 1) :=
  ⟨theorem26Phi_apply_gen_pow hs, mem_ker_theorem26Phi_iff, natCard_ker_theorem26Phi hs⟩

/-- Centralizer $C_G(h) = \{g \in G \mid \varphi_s(h)(g) = g\}$ has cardinality $2$ (isomorphic to
$C_2$). -/
theorem natCard_centralizer_theorem26G_gen {s : ℕ} (hs : 1 ≤ s) :
    Nat.card {g : Theorem26G // theorem26Phi s (theorem26Gen s) g = g} = 2 := by
  classical
  let _ := Fintype.ofFinite Theorem26G
  have hgen : theorem26Phi s (theorem26Gen s) = frobAutG := by
    simpa [theorem26PhiAuto] using theorem26Phi_apply_gen_pow hs 1
  have hfix : ∀ g : Theorem26G, frobAutG g = g ↔
      g = 1 ∨ g = ⟨Multiplicative.ofAdd (1 : F8), 1⟩ := by
    rintro ⟨a, b⟩; rw [SemidirectProduct.ext_iff]
    constructor
    · rintro ⟨ha, hb⟩
      have ha' : (Multiplicative.toAdd a) ^ 2 = Multiplicative.toAdd a := by
        simpa [frobAutG, frobF8_apply] using congrArg Multiplicative.toAdd ha
      have hb' : (b : F8) ^ 2 = (b : F8) := by
        simpa [frobAutG, frobF8_apply] using congrArg (fun u : Theorem26B ↦ (u : F8)) hb
      have hb1 : b = 1 := Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp (by
        calc (b : F8) * ((b : F8) - 1) = (b : F8) ^ 2 - (b : F8) := by ring
          _ = 0 := sub_eq_zero.mpr hb')).resolve_left b.ne_zero))
      have ha01 : Multiplicative.toAdd a = 0 ∨ Multiplicative.toAdd a = 1 := by
        rcases mul_eq_zero.mp (by
          calc Multiplicative.toAdd a * (Multiplicative.toAdd a - 1)
              = (Multiplicative.toAdd a) ^ 2 - Multiplicative.toAdd a := by ring
            _ = 0 := sub_eq_zero.mpr ha') with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      rcases ha01 with h0 | h1
      · left; refine SemidirectProduct.ext (Multiplicative.toAdd.injective (by simpa using h0)) hb1
      · right; refine SemidirectProduct.ext (Multiplicative.toAdd.injective (by simpa using h1)) hb1
    · rintro (h0 | h1)
      · rw [h0]; simp
      · rw [h1]; refine ⟨Multiplicative.toAdd.injective (by simp [frobAutG, frobF8_apply]),
          Units.ext (by simp [frobAutG, frobF8_apply])⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun g : Theorem26G ↦
      theorem26Phi s (theorem26Gen s) g = g) =
      {1, ⟨Multiplicative.ofAdd (1 : F8), 1⟩} := by ext g; simp [hgen, hfix]
  rw [hfilt, Finset.card_pair]
  intro h1; exact zero_ne_one (congrArg (fun g : Theorem26G ↦ Multiplicative.toAdd g.left) h1)

/-- The semidirect product $K = G \rtimes_\varphi H$ of order $56 \cdot 3^s$. -/
abbrev Theorem26K (s : ℕ) := Theorem26G ⋊[theorem26Phi s] Theorem26H s

instance instFiniteTheorem26K (s : ℕ) : Finite (Theorem26K s) :=
  Finite.of_equiv (Theorem26G × Theorem26H s)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun k ↦ (k.left, k.right), fun _ ↦ rfl, fun k ↦ by cases k; rfl⟩

/-- $|G \times H| = 56 \cdot 3^s$. -/
theorem natCard_theorem26G_prod_H (s : ℕ) :
    Nat.card (Theorem26G × Theorem26H s) = 56 * 3 ^ s := by
  rw [Nat.card_prod, natCard_theorem26G, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- $|K| = 56 \cdot 3^s$. -/
theorem natCard_theorem26K (s : ℕ) :
    Nat.card (Theorem26K s) = 56 * 3 ^ s := by
  let e : Theorem26K s ≃ Theorem26G × Theorem26H s :=
    ⟨fun k ↦ (k.left, k.right), fun p ↦ ⟨p.1, p.2⟩,
      fun k ↦ by cases k; rfl, fun p ↦ by cases p; rfl⟩
  rw [Nat.card_congr e, natCard_theorem26G_prod_H]

/-! ### 3. Exact Order Types of $G \times H$ and $K = G \rtimes_\varphi H$ -/

private lemma not_dvd_pow_three {p : ℕ} (hp : Nat.Coprime p 3) (h1 : ¬ p ∣ 1) (i : ℕ) :
    ¬ p ∣ 3 ^ i :=
  fun h ↦ h1 ((hp.pow_right i).gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h)

private lemma not_two_dvd_pow_three (i : ℕ) : ¬ 2 ∣ 3 ^ i :=
  not_dvd_pow_three (by decide) (by decide) i

private lemma not_seven_dvd_pow_three (i : ℕ) : ¬ 7 ∣ 3 ^ i :=
  not_dvd_pow_three (by decide) (by decide) i

private lemma not_seven_dvd_two_mul_pow_three (i : ℕ) : ¬ 7 ∣ 2 * 3 ^ i := fun h ↦
  (by decide : ¬ 7 ∣ 1) (((by decide : Nat.Coprime 7 2).mul_right
    ((by decide : Nat.Coprime 7 3).pow_right i)).gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h)

private lemma not_two_dvd_seven_mul_pow_three (i : ℕ) : ¬ 2 ∣ 7 * 3 ^ i := fun h ↦
  (by decide : ¬ 2 ∣ 1) (((by decide : Nat.Coprime 2 7).mul_right
    ((by decide : Nat.Coprime 2 3).pow_right i)).gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h)

private lemma orderType_theorem26H (s : ℕ) (d : ℕ) :
    Monoid.orderType (Theorem26H s) d =
      if d = 1 then 1
      else if ∃ i ∈ Finset.Icc 1 s, d = 3 ^ i then 2 * (d / 3)
      else 0 := by
  classical
  let _ := Fintype.ofFinite (Theorem26H s)
  have hcard : Nat.card (Theorem26H s) = 3 ^ s := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  by_cases hd1 : d = 1
  · subst hd1; simp
  · rw [ite_eq_right hd1]
    by_cases hex : ∃ i ∈ Finset.Icc 1 s, d = 3 ^ i
    · rw [ite_eq_left hex]; obtain ⟨i, hi, rfl⟩ := hex; rw [Finset.mem_Icc] at hi
      have hsub : Monoid.powSolSet (3 ^ i) (Theorem26H s) =
          Monoid.powSolSet (3 ^ (i - 1)) (Theorem26H s) ∪
            Monoid.orderSlice (3 ^ i) (Theorem26H s) := by
        ext u; simp only [Monoid.mem_powSolSet_iff, Monoid.mem_orderSlice_iff, Set.mem_union,
          ← orderOf_dvd_iff_pow_eq_one, Nat.dvd_prime_pow Nat.prime_three]
        exact ⟨fun ⟨k, hki, hord⟩ ↦ (eq_or_ne k i).elim (fun h ↦ Or.inr (h ▸ hord))
          (fun h ↦ Or.inl ⟨k, by omega, hord⟩),
          fun h ↦ h.elim (fun ⟨k, _, hord⟩ ↦ ⟨k, by omega, hord⟩) (fun hord ↦ ⟨i, le_rfl, hord⟩)⟩
      have hdisj : Disjoint (Monoid.powSolSet (3 ^ (i - 1)) (Theorem26H s))
          (Monoid.orderSlice (3 ^ i) (Theorem26H s)) := Set.disjoint_left.mpr fun u hu1 hu2 ↦ by
        rw [Monoid.mem_powSolSet_iff, ← orderOf_dvd_iff_pow_eq_one] at hu1
        rw [Monoid.mem_orderSlice_iff] at hu2; rw [hu2] at hu1
        have := Nat.le_of_dvd (pow_pos (by decide : 0 < 3) (i - 1)) hu1
        have := Nat.pow_lt_pow_right (by decide : 1 < 3) (by omega : i - 1 < i); omega
      have hexp : (Monoid.powSolSet (3 ^ i) (Theorem26H s)).ncard =
          (Monoid.powSolSet (3 ^ (i - 1)) (Theorem26H s)).ncard +
            (Monoid.orderSlice (3 ^ i) (Theorem26H s)).ncard := by
        rw [hsub, Set.ncard_union_eq hdisj]
      simp only [← Nat.card_coe_set_eq, ← Monoid.exponentType_def, ← Monoid.orderType_def,
        Monoid.exponentType_multiplicative_zmod, Nat.gcd_eq_left (pow_dvd_pow 3 hi.2),
        Nat.gcd_eq_left (pow_dvd_pow 3 (by omega : i - 1 ≤ s))] at hexp
      have hpow : 3 ^ i = 3 * 3 ^ (i - 1) := pow_three_eq_three_mul hi.1
      omega
    · rw [ite_eq_right hex, Monoid.orderType_def]
      have hemp : Monoid.orderSlice d (Theorem26H s) = ∅ := by
        ext u; simp only [Monoid.mem_orderSlice_iff, Set.mem_empty_iff_false, iff_false]
        intro hord; have hdvd : d ∣ 3 ^ s := hcard ▸ hord ▸ orderOf_dvd_natCard u
        rw [Nat.dvd_prime_pow Nat.prime_three] at hdvd; obtain ⟨i, his, rfl⟩ := hdvd
        rcases eq_or_ne i 0 with rfl | hi0
        · exact hd1 rfl
        · exact hex ⟨i, Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hi0, his⟩, rfl⟩
      rw [hemp, Nat.card_coe_set_eq, Set.ncard_empty]

private lemma orderType_theorem26H_three_pow {s i : ℕ} (hi : i ∈ Finset.Icc 1 s) :
    Monoid.orderType (Theorem26H s) (3 ^ i) = 2 * (3 ^ i / 3) := by
  have hne1 : 3 ^ i ≠ 1 :=
    (Nat.one_lt_pow (Nat.ne_of_gt (Finset.mem_Icc.mp hi).1) (by decide : 1 < 3)).ne'
  rw [orderType_theorem26H, ite_eq_right hne1, ite_eq_left ⟨i, hi, rfl⟩]

private lemma orderOf_theorem26G_dvd_56 (g : Theorem26G) : orderOf g ∣ 56 := by
  rw [← natCard_theorem26G]; exact orderOf_dvd_natCard g

private lemma orderOf_theorem26H_dvd_pow (s : ℕ) (u : Theorem26H s) : orderOf u ∣ 3 ^ s := by
  calc orderOf u ∣ Nat.card (Theorem26H s) := orderOf_dvd_natCard u
    _ = 3 ^ s := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma coprime_orderOf_GH {s : ℕ} (g : Theorem26G) (u : Theorem26H s) :
    Nat.Coprime (orderOf g) (orderOf u) :=
  (((by decide : Nat.Coprime 56 3).pow_right s).coprime_dvd_left
    (orderOf_theorem26G_dvd_56 g)).coprime_dvd_right (orderOf_theorem26H_dvd_pow s u)

private lemma orderOf_prod_GH {s : ℕ} (p : Theorem26G × Theorem26H s) :
    orderOf p = orderOf p.1 * orderOf p.2 := by
  rw [Prod.orderOf, (coprime_orderOf_GH p.1 p.2).lcm_eq_mul]

private lemma orderOf_theorem26G_cases (g : Theorem26G) :
    orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 7 := by
  have hpos := orderType_theorem26G (orderOf g)
  have hne : Monoid.orderType Theorem26G (orderOf g) ≠ 0 := by
    rw [Monoid.orderType_def]
    have : Nonempty (Monoid.orderSlice (orderOf g) Theorem26G) := ⟨⟨g, rfl⟩⟩
    exact Nat.card_pos.ne'
  rw [hpos] at hne; split_ifs at hne with h1 h2 h7
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h7)
  · exact absurd rfl hne

private lemma card_fiber_prod_GH (s a b : ℕ) :
    Nat.card {p : Theorem26G × Theorem26H s // orderOf p.1 = a ∧ orderOf p.2 = b} =
      Monoid.orderType Theorem26G a * Monoid.orderType (Theorem26H s) b := by
  let e : {p : Theorem26G × Theorem26H s // orderOf p.1 = a ∧ orderOf p.2 = b} ≃
      Monoid.orderSlice a Theorem26G × Monoid.orderSlice b (Theorem26H s) :=
    ⟨fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩),
      fun q ↦ ⟨(q.1.1, q.2.1), ⟨q.1.2, q.2.2⟩⟩,
      fun p ↦ by rcases p with ⟨⟨_, _⟩, _⟩; rfl,
      fun q ↦ by rcases q with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, Monoid.orderType_def, Monoid.orderType_def]

/-- Exact order type of $G \times H$ for every $s \ge 0$ and every $d \in \mathbb{N}$. -/
theorem orderType_theorem26G_prod_H (s d : ℕ) :
    Monoid.orderType (Theorem26G × Theorem26H s) d =
      if d = 1 then 1
      else if d = 2 then 7
      else if d = 7 then 48
      else if ∃ i ∈ Finset.Icc 1 s, d = 3 ^ i then 2 * (d / 3)
      else if ∃ i ∈ Finset.Icc 1 s, d = 2 * 3 ^ i then 14 * (d / 6)
      else if ∃ i ∈ Finset.Icc 1 s, d = 7 * 3 ^ i then 96 * (d / 21)
      else 0 := by
  classical
  let _ := Fintype.ofFinite Theorem26G
  let _ := Fintype.ofFinite (Theorem26H s)
  let _ := Fintype.ofFinite (Theorem26G × Theorem26H s)
  have hpart : Monoid.orderType (Theorem26G × Theorem26H s) d =
      Monoid.orderType (Theorem26H s) d +
      (if 2 ∣ d then 7 * Monoid.orderType (Theorem26H s) (d / 2) else 0) +
      (if 7 ∣ d then 48 * Monoid.orderType (Theorem26H s) (d / 7) else 0) := by
    let s1 := Finset.univ.filter fun p : Theorem26G × Theorem26H s ↦
      orderOf p.1 = 1 ∧ orderOf p.2 = d
    let s2 := Finset.univ.filter fun p : Theorem26G × Theorem26H s ↦
      2 ∣ d ∧ orderOf p.1 = 2 ∧ orderOf p.2 = d / 2
    let s7 := Finset.univ.filter fun p : Theorem26G × Theorem26H s ↦
      7 ∣ d ∧ orderOf p.1 = 7 ∧ orderOf p.2 = d / 7
    have hunion : (Finset.univ.filter fun p : Theorem26G × Theorem26H s ↦ orderOf p = d) =
        s1 ∪ (s2 ∪ s7) := by
      ext p; simp only [s1, s2, s7, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, orderOf_prod_GH]
      rcases orderOf_theorem26G_cases p.1 with h1 | h2 | h7
      · rw [h1, one_mul]; exact ⟨fun hd ↦ Or.inl ⟨rfl, hd⟩, by rintro (⟨_, hd⟩ | _ | _) <;> omega⟩
      · rw [h2]; exact ⟨fun hd ↦ Or.inr (Or.inl ⟨⟨orderOf p.2, hd.symm⟩, rfl, by omega⟩),
          by rintro (_ | ⟨_, _, _⟩ | _) <;> omega⟩
      · rw [h7]; exact ⟨fun hd ↦ Or.inr (Or.inr ⟨⟨orderOf p.2, hd.symm⟩, rfl, by omega⟩),
          by rintro (_ | _ | ⟨_, _, _⟩) <;> omega⟩
    have hdisj1 : Disjoint s1 (s2 ∪ s7) := Finset.disjoint_left.mpr fun p hp1 hp27 ↦ by
      simp only [s1, s2, s7, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp1 hp27; rcases hp27 with ⟨_, h2, _⟩ | ⟨_, h7, _⟩ <;> omega
    have hdisj2 : Disjoint s2 s7 := Finset.disjoint_left.mpr fun p hp2 hp7 ↦ by
      simp only [s2, s7, Finset.mem_filter, Finset.mem_univ, true_and] at hp2 hp7; omega
    have hc1 : s1.card = Monoid.orderType (Theorem26H s) d := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, card_fiber_prod_GH,
        orderType_theorem26G 1]; simp
    have hcdvd : ∀ (k c : ℕ), Monoid.orderType Theorem26G k = c →
        (Finset.univ.filter fun p : Theorem26G × Theorem26H s ↦
          k ∣ d ∧ orderOf p.1 = k ∧ orderOf p.2 = d / k).card =
        if k ∣ d then c * Monoid.orderType (Theorem26H s) (d / k) else 0 := fun k c hck ↦ by
      by_cases hdvd : k ∣ d
      · rw [ite_eq_left hdvd]
        have hf : (Finset.univ.filter fun p : Theorem26G × Theorem26H s ↦
            k ∣ d ∧ orderOf p.1 = k ∧ orderOf p.2 = d / k) =
          Finset.univ.filter fun p : Theorem26G × Theorem26H s ↦
            orderOf p.1 = k ∧ orderOf p.2 = d / k := by ext p; simp [hdvd]
        rw [hf, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, card_fiber_prod_GH, hck]
      · rw [ite_eq_right hdvd]
        have hf : (Finset.univ.filter fun p : Theorem26G × Theorem26H s ↦
            k ∣ d ∧ orderOf p.1 = k ∧ orderOf p.2 = d / k) = ∅ := by ext p; simp [hdvd]
        rw [hf, Finset.card_empty]
    rw [Monoid.orderType_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [Monoid.mem_orderSlice_iff]
    rw [hunion, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
      hc1, hcdvd 2 7 (by simp [orderType_theorem26G]),
      hcdvd 7 48 (by simp [orderType_theorem26G]), add_assoc]
  rw [hpart]
  by_cases hd1 : d = 1
  · subst hd1; rw [ite_eq_left rfl, orderType_theorem26H]; simp
  rw [ite_eq_right hd1]
  by_cases hd2 : d = 2
  · subst hd2; rw [ite_eq_left rfl, orderType_theorem26H, orderType_theorem26H]; simp
  rw [ite_eq_right hd2]
  by_cases hd7 : d = 7
  · subst hd7; rw [ite_eq_left rfl, orderType_theorem26H, orderType_theorem26H, ite_eq_right hd1,
      ite_eq_right (fun ⟨i, _, hi⟩ ↦ not_seven_dvd_pow_three i ⟨1, by omega⟩)]; simp
  rw [ite_eq_right hd7]
  by_cases h3i : ∃ i ∈ Finset.Icc 1 s, d = 3 ^ i
  · rw [ite_eq_left h3i]; obtain ⟨i, hi, rfl⟩ := h3i
    rw [ite_eq_right (not_two_dvd_pow_three i), ite_eq_right (not_seven_dvd_pow_three i),
      orderType_theorem26H_three_pow hi]; ring
  rw [ite_eq_right h3i]
  by_cases h23i : ∃ i ∈ Finset.Icc 1 s, d = 2 * 3 ^ i
  · rw [ite_eq_left h23i]; obtain ⟨i, hi, rfl⟩ := h23i
    rw [ite_eq_left (dvd_mul_right 2 _), ite_eq_right (not_seven_dvd_two_mul_pow_three i),
      orderType_theorem26H, ite_eq_right hd1, ite_eq_right h3i,
      Nat.mul_div_right _ (by decide : 0 < 2), orderType_theorem26H_three_pow hi,
      show 2 * 3 ^ i / 6 = 3 ^ i / 3 by omega]; ring
  rw [ite_eq_right h23i]
  by_cases h73i : ∃ i ∈ Finset.Icc 1 s, d = 7 * 3 ^ i
  · rw [ite_eq_left h73i]; obtain ⟨i, hi, rfl⟩ := h73i
    rw [ite_eq_right (not_two_dvd_seven_mul_pow_three i), ite_eq_left (dvd_mul_right 7 _),
      orderType_theorem26H, ite_eq_right hd1, ite_eq_right h3i,
      Nat.mul_div_right _ (by decide : 0 < 7), orderType_theorem26H_three_pow hi,
      show 7 * 3 ^ i / 21 = 3 ^ i / 3 by omega]; ring
  rw [ite_eq_right h73i, orderType_theorem26H, ite_eq_right hd1, ite_eq_right h3i]
  have hterm2 : (if 2 ∣ d then 7 * Monoid.orderType (Theorem26H s) (d / 2) else 0) = 0 := by
    rw [orderType_theorem26H]; split_ifs with hdvd2 hd2_1 hex2 <;> try rfl
    · omega
    · obtain ⟨i, hi, hdi⟩ := hex2; exact absurd ⟨i, hi, by omega⟩ h23i
  have hterm7 : (if 7 ∣ d then 48 * Monoid.orderType (Theorem26H s) (d / 7) else 0) = 0 := by
    rw [orderType_theorem26H]; split_ifs with hdvd7 hd7_1 hex7 <;> try rfl
    · omega
    · obtain ⟨i, hi, hdi⟩ := hex7; exact absurd ⟨i, hi, by omega⟩ h73i
  rw [hterm2, hterm7]

private lemma orderOf_ker_pair_eq {s : ℕ} (hs : 1 ≤ s) (g : Theorem26G)
    (u : (theorem26Phi s).ker) :
    orderOf (⟨g, u.1⟩ : Theorem26K s) = orderOf (g, kerMulEquivPred hs u) := by
  rw [orderOf_eq_orderOf_iff]; intro n
  have hpow : (⟨g, u.1⟩ : Theorem26K s) ^ n = ⟨g ^ n, u.1 ^ n⟩ :=
    SemidirectProduct.pow_of_mem_ker (hg := u.2) n
  simp only [hpow, SemidirectProduct.ext_iff, Prod.ext_iff, Prod.pow_fst, Prod.pow_snd,
    SemidirectProduct.one_left, SemidirectProduct.one_right, Prod.fst_one, Prod.snd_one]
  refine and_congr_right fun _ ↦ ?_
  have h1 : u ^ n = 1 ↔ kerMulEquivPred hs u ^ n = 1 := by
    rw [← map_pow, map_eq_one_iff _ (kerMulEquivPred hs).injective]
  simpa [Subgroup.coe_pow, Subtype.ext_iff] using h1

private lemma card_ker_piece_orderSlice {s : ℕ} (hs : 1 ≤ s) (d : ℕ) :
    Nat.card {k : Theorem26K s // k.right ∈ (theorem26Phi s).ker ∧ orderOf k = d} =
      Monoid.orderType (Theorem26G × Theorem26H (s - 1)) d := by
  let e : {k : Theorem26K s // k.right ∈ (theorem26Phi s).ker ∧ orderOf k = d} ≃
      Monoid.orderSlice d (Theorem26G × Theorem26H (s - 1)) :=
    { toFun := fun k ↦
        ⟨(k.1.left, kerMulEquivPred hs ⟨k.1.right, k.2.1⟩), by
          rw [Monoid.mem_orderSlice_iff, ← orderOf_ker_pair_eq hs]; exact k.2.2⟩
      invFun := fun p ↦
        ⟨⟨p.1.1, ((kerMulEquivPred hs).symm p.1.2).1⟩, ((kerMulEquivPred hs).symm p.1.2).2, by
          rw [orderOf_ker_pair_eq hs p.1.1 ((kerMulEquivPred hs).symm p.1.2),
            (kerMulEquivPred hs).apply_symm_apply]; exact p.2⟩
      left_inv := fun k ↦ Subtype.ext (SemidirectProduct.ext rfl
        (congrArg Subtype.val ((kerMulEquivPred hs).symm_apply_apply ⟨k.1.right, k.2.1⟩)))
      right_inv := fun p ↦ Subtype.ext (Prod.ext rfl
        ((kerMulEquivPred hs).apply_symm_apply p.1.2)) }
  rw [Nat.card_congr e, Monoid.orderType_def]

private noncomputable def trF8 (y : F8) : F8 := y + y ^ 2 + y ^ 4

private lemma f8_add_sq (y₁ y₂ : F8) : (y₁ + y₂) ^ 2 = y₁ ^ 2 + y₂ ^ 2 := by
  calc (y₁ + y₂) ^ 2 = y₁ ^ 2 + y₂ ^ 2 + (y₁ * y₂ + y₁ * y₂) := by ring
    _ = y₁ ^ 2 + y₂ ^ 2 + 0 := by rw [CharTwo.add_self_eq_zero]
    _ = y₁ ^ 2 + y₂ ^ 2 := add_zero _

private lemma trF8_add (y₁ y₂ : F8) : trF8 (y₁ + y₂) = trF8 y₁ + trF8 y₂ := by
  have h4 : (y₁ + y₂) ^ 4 = y₁ ^ 4 + y₂ ^ 4 := by
    rw [show (y₁ + y₂) ^ 4 = ((y₁ + y₂) ^ 2) ^ 2 by ring, f8_add_sq, f8_add_sq]; ring
  unfold trF8; rw [f8_add_sq, h4]; ring

private lemma trF8_one : trF8 1 = 1 := by
  unfold trF8; simpa using CharTwo.add_self_eq_zero (1 : F8)

private lemma trF8_zero_or_one (y : F8) : trF8 y = 0 ∨ trF8 y = 1 := by
  have hsq : (trF8 y) ^ 2 = y ^ 2 + y ^ 4 + y ^ 8 := by unfold trF8; rw [f8_add_sq, f8_add_sq]; ring
  have hprod : trF8 y * (trF8 y - 1) = 0 := by
    calc trF8 y * (trF8 y - 1) = (trF8 y) ^ 2 - trF8 y := by ring
      _ = (y ^ 2 + y ^ 4 + y) - trF8 y := by rw [hsq, f8_pow_eight]
      _ = 0 := by unfold trF8; ring
  rcases mul_eq_zero.mp hprod with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

private lemma natCard_trF8_eq_zero : Nat.card {y : F8 // trF8 y = 0} = 4 := by
  classical
  let _ := Fintype.ofFinite F8
  have hinv : ∀ y : F8, y + 1 + 1 = y := fun y ↦ by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  let e : {y : F8 // trF8 y = 0} ≃ {y : F8 // trF8 y ≠ 0} :=
    { toFun := fun y ↦ ⟨y.1 + 1, by rw [trF8_add, y.2, trF8_one, zero_add]; exact one_ne_zero⟩
      invFun := fun z ↦ ⟨z.1 + 1, by
        rw [trF8_add, (trF8_zero_or_one z.1).resolve_left z.2, trF8_one]
        exact CharTwo.add_self_eq_zero 1⟩
      left_inv := fun y ↦ Subtype.ext (hinv y.1)
      right_inv := fun z ↦ Subtype.ext (hinv z.1) }
  have hsum : Nat.card {y : F8 // trF8 y = 0} + Nat.card {y : F8 // trF8 y ≠ 0} = 8 := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, ← Nat.card_eq_fintype_card,
      natCard_f8]
  have h2 : Nat.card {y : F8 // trF8 y = 0} + Nat.card {y : F8 // trF8 y = 0} = 8 := by
    rw [Nat.card_congr e]; convert hsum using 2; exact Nat.card_congr e.symm
  omega

private noncomputable def normG (r : ℕ) (g : Theorem26G) : Theorem26G :=
  g * (frobAutG ^ r) g * (frobAutG ^ (2 * r)) g

private lemma frob_unit_val_pow (k : ℕ) (b : Theorem26B) :
    ((Units.mapEquiv (frobF8 ^ k).toMulEquiv b : Theorem26B) : F8) = (b : F8) ^ (2 ^ k) := by
  simp [Units.coe_mapEquiv, frobF8_pow_apply]

private lemma normG_one_apply (a : Theorem26A) (b : Theorem26B) :
    normG 1 ⟨a, b⟩ =
      ⟨Multiplicative.ofAdd ((b⁻¹ : F8) * trF8 ((b : F8) * Multiplicative.toAdd a)), 1⟩ := by
  unfold normG; simp only [frobAutG_pow_apply]; refine SemidirectProduct.ext ?_ ?_
  · apply Multiplicative.toAdd.injective
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      toAdd_mul, toAdd_mul, toAdd_ofAdd, theorem26Psi_apply, toAdd_ofAdd, frobF8_pow_apply,
      theorem26Psi_apply, toAdd_ofAdd, frobF8_pow_apply, Units.val_mul, frob_unit_val_pow]
    unfold trF8; have hinv : (b⁻¹ : F8) * (b : F8) = 1 := inv_mul_cancel₀ b.ne_zero
    calc Multiplicative.toAdd a + (b : F8) * (Multiplicative.toAdd a) ^ (2 ^ 1) +
          ((b : F8) * (b : F8) ^ (2 ^ 1)) * (Multiplicative.toAdd a) ^ (2 ^ (2 * 1))
        = ((b⁻¹ : F8) * (b : F8)) * Multiplicative.toAdd a +
            ((b⁻¹ : F8) * (b : F8)) * ((b : F8) * Multiplicative.toAdd a ^ 2) +
            ((b⁻¹ : F8) * (b : F8)) * ((b : F8) ^ 3 * Multiplicative.toAdd a ^ 4) := by
          rw [hinv, one_mul, one_mul, one_mul]; ring
      _ = (b⁻¹ : F8) * ((b : F8) * Multiplicative.toAdd a +
            ((b : F8) * Multiplicative.toAdd a) ^ 2 +
            ((b : F8) * Multiplicative.toAdd a) ^ 4) := by ring
  · ext; rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, Units.val_mul, Units.val_mul,
      Units.val_one, frob_unit_val_pow, frob_unit_val_pow]
    calc (b : F8) * (b : F8) ^ (2 ^ 1) * (b : F8) ^ (2 ^ (2 * 1)) = (b : F8) ^ 7 := by ring
      _ = 1 := f8_unit_pow_seven b

private lemma normG_two_apply (a : Theorem26A) (b : Theorem26B) :
    normG 2 ⟨a, b⟩ =
      ⟨Multiplicative.ofAdd ((b : F8) ^ 2 * trF8 ((b⁻¹ : F8) ^ 2 * Multiplicative.toAdd a)),
        1⟩ := by
  unfold normG; simp only [frobAutG_pow_apply]; refine SemidirectProduct.ext ?_ ?_
  · apply Multiplicative.toAdd.injective
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      toAdd_mul, toAdd_mul, toAdd_ofAdd, theorem26Psi_apply, toAdd_ofAdd, frobF8_pow_apply,
      theorem26Psi_apply, toAdd_ofAdd, frobF8_pow_apply, Units.val_mul, frob_unit_val_pow]
    have ha16 : (Multiplicative.toAdd a) ^ (2 ^ (2 * 2)) = (Multiplicative.toAdd a) ^ 2 := by
      rw [show 2 ^ (2 * 2) = 8 * 2 by norm_num, pow_mul, f8_pow_eight]
    rw [ha16]; unfold trF8
    have hinv : (b : F8) * (b⁻¹ : F8) = 1 := mul_inv_cancel₀ b.ne_zero
    have h9 : (b : F8) ^ 9 = (b : F8) ^ 2 := by
      rw [show 9 = 7 + 2 by norm_num, pow_add, f8_unit_pow_seven, one_mul]
    symm
    calc (b : F8) ^ 2 * ((b⁻¹ : F8) ^ 2 * Multiplicative.toAdd a +
          ((b⁻¹ : F8) ^ 2 * Multiplicative.toAdd a) ^ 2 +
          ((b⁻¹ : F8) ^ 2 * Multiplicative.toAdd a) ^ 4)
        = ((b : F8) * (b⁻¹ : F8)) ^ 2 * Multiplicative.toAdd a +
            (b : F8) ^ 2 * (b⁻¹ : F8) ^ 4 * Multiplicative.toAdd a ^ 2 +
            (b : F8) ^ 2 * (b⁻¹ : F8) ^ 8 * Multiplicative.toAdd a ^ 4 := by ring
      _ = ((b : F8) * (b⁻¹ : F8)) ^ 2 * Multiplicative.toAdd a +
            (b : F8) ^ 9 * (b⁻¹ : F8) ^ 4 * Multiplicative.toAdd a ^ 2 +
            (b : F8) ^ 9 * (b⁻¹ : F8) ^ 8 * Multiplicative.toAdd a ^ 4 := by rw [h9]
      _ = ((b : F8) * (b⁻¹ : F8)) ^ 2 * Multiplicative.toAdd a +
            (b : F8) ^ 5 * ((b : F8) * (b⁻¹ : F8)) ^ 4 * Multiplicative.toAdd a ^ 2 +
            (b : F8) * ((b : F8) * (b⁻¹ : F8)) ^ 8 * Multiplicative.toAdd a ^ 4 := by ring
      _ = Multiplicative.toAdd a + (b : F8) * (Multiplicative.toAdd a) ^ (2 ^ 2) +
            ((b : F8) * (b : F8) ^ (2 ^ 2)) * (Multiplicative.toAdd a) ^ 2 := by
          rw [hinv]; ring
  · ext; rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, Units.val_mul, Units.val_mul,
      Units.val_one, frob_unit_val_pow, frob_unit_val_pow]
    calc (b : F8) * (b : F8) ^ (2 ^ 2) * (b : F8) ^ (2 ^ (2 * 2)) = ((b : F8) ^ 7) ^ 3 := by ring
      _ = 1 := by rw [f8_unit_pow_seven, one_pow]

private lemma normG_sq_eq_one {r : ℕ} (hr : r = 1 ∨ r = 2) (g : Theorem26G) :
    normG r g ^ 2 = 1 := by
  cases g with | mk a b =>
  rcases hr with rfl | rfl
  · rw [normG_one_apply, sq]; refine SemidirectProduct.ext ?_ (by simp)
    simpa [sq] using theorem26A_sq_eq_one _
  · rw [normG_two_apply, sq]; refine SemidirectProduct.ext ?_ (by simp)
    simpa [sq] using theorem26A_sq_eq_one _

private lemma normG_one_eq_one_iff (g : Theorem26G) :
    normG 1 g = 1 ↔ trF8 ((g.right : F8) * Multiplicative.toAdd g.left) = 0 := by
  rcases g with ⟨a, b⟩
  rw [normG_one_apply, SemidirectProduct.ext_iff, SemidirectProduct.one_left]
  simp [inv_ne_zero b.ne_zero]

private lemma normG_two_eq_one_iff (g : Theorem26G) :
    normG 2 g = 1 ↔ trF8 ((g.right⁻¹ : F8) ^ 2 * Multiplicative.toAdd g.left) = 0 := by
  rcases g with ⟨a, b⟩
  rw [normG_two_apply, SemidirectProduct.ext_iff, SemidirectProduct.one_left]
  simp [pow_ne_zero 2 b.ne_zero]

private lemma natCard_trF8_mul_eq_zero {c : F8} (hc : c ≠ 0) :
    Nat.card {a : F8 // trF8 (c * a) = 0} = 4 := by
  let e : {a : F8 // trF8 (c * a) = 0} ≃ {y : F8 // trF8 y = 0} :=
    { toFun := fun a ↦ ⟨c * a.1, a.2⟩
      invFun := fun y ↦ ⟨c⁻¹ * y.1, by
        have h : c * (c⁻¹ * y.1) = y.1 := by rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
        simpa [h] using y.2⟩
      left_inv := fun a ↦ Subtype.ext (by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul])
      right_inv := fun y ↦ Subtype.ext (by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]) }
  rw [Nat.card_congr e, natCard_trF8_eq_zero]

private lemma natCard_normG_eq_one {r : ℕ} (hr : r = 1 ∨ r = 2) :
    Nat.card {g : Theorem26G // normG r g = 1} = 28 := by
  classical
  let _ := Fintype.ofFinite Theorem26B
  rcases hr with rfl | rfl
  · let e : {g : Theorem26G // normG 1 g = 1} ≃
        Σ b : Theorem26B, {a : F8 // trF8 ((b : F8) * a) = 0} :=
      { toFun := fun g ↦ ⟨g.1.right, ⟨Multiplicative.toAdd g.1.left,
          (normG_one_eq_one_iff g.1).mp g.2⟩⟩
        invFun := fun p ↦ ⟨⟨Multiplicative.ofAdd p.2.1, p.1⟩,
          (normG_one_eq_one_iff _).mpr p.2.2⟩
        left_inv := fun g ↦ by rcases g with ⟨⟨_, _⟩, _⟩; rfl
        right_inv := fun p ↦ by rcases p with ⟨_, ⟨_, _⟩⟩; rfl }
    rw [Nat.card_congr e, Nat.card_sigma]
    simp_rw [fun b : Theorem26B ↦ natCard_trF8_mul_eq_zero b.ne_zero,
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_theorem26B]; rfl
  · let e : {g : Theorem26G // normG 2 g = 1} ≃
        Σ b : Theorem26B, {a : F8 // trF8 ((b⁻¹ : F8) ^ 2 * a) = 0} :=
      { toFun := fun g ↦ ⟨g.1.right, ⟨Multiplicative.toAdd g.1.left,
          (normG_two_eq_one_iff g.1).mp g.2⟩⟩
        invFun := fun p ↦ ⟨⟨Multiplicative.ofAdd p.2.1, p.1⟩,
          (normG_two_eq_one_iff _).mpr p.2.2⟩
        left_inv := fun g ↦ by rcases g with ⟨⟨_, _⟩, _⟩; rfl
        right_inv := fun p ↦ by rcases p with ⟨_, ⟨_, _⟩⟩; rfl }
    rw [Nat.card_congr e, Nat.card_sigma]
    simp_rw [fun b : Theorem26B ↦ natCard_trF8_mul_eq_zero (pow_ne_zero 2 (inv_ne_zero b.ne_zero)),
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_theorem26B]; rfl

private lemma orderOf_outside_ker [DecidableEq Theorem26G] {s : ℕ} (hs : 1 ≤ s) (g : Theorem26G)
    {u : Theorem26H s} (hu : u ∉ (theorem26Phi s).ker) :
    orderOf (⟨g, u⟩ : Theorem26K s) =
      if normG ((Multiplicative.toAdd u).val % 3) g = 1 then 3 ^ s else 2 * 3 ^ s := by
  have hnot3 : ¬ 3 ∣ (Multiplicative.toAdd u).val := (mem_ker_theorem26Phi_iff u).not.mp hu
  have hpow' := pow_three_eq_three_mul hs
  have hordu : orderOf u = 3 ^ s := by
    obtain ⟨k, _, hordk⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (orderOf_theorem26H_dvd_pow s u)
    rcases eq_or_ne k s with rfl | hne
    · exact hordk
    · exfalso
      have hpow1 : u ^ (3 ^ (s - 1)) = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one, hordk]; exact pow_dvd_pow 3 (by omega)
      apply hnot3
      have hpow1' := congrArg Multiplicative.toAdd hpow1
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ← ZMod.natCast_zmod_val (Multiplicative.toAdd u),
        ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hpow1'
      have hpow1'' : 3 * 3 ^ (s - 1) ∣ (Multiplicative.toAdd u).val * 3 ^ (s - 1) := by
        simpa [mul_comm] using (hpow' ▸ hpow1')
      exact Nat.dvd_of_mul_dvd_mul_right (pow_pos (by decide : 0 < 3) (s - 1)) hpow1''
  have hphi_u : theorem26Phi s u = frobAutG ^ ((Multiplicative.toAdd u).val % 3) := by
    change theorem26PhiAuto (Multiplicative.toAdd u).val = _
    unfold theorem26PhiAuto; exact (frobAutG_pow_mod_three _).symm
  have hcube : (⟨g, u⟩ : Theorem26K s) ^ 3 =
      ⟨normG ((Multiplicative.toAdd u).val % 3) g, u ^ 3⟩ := by
    have hphi_u2 : theorem26Phi s (u * u) =
        frobAutG ^ (2 * ((Multiplicative.toAdd u).val % 3)) := by
      rw [map_mul, hphi_u, ← pow_add, two_mul]
    rw [pow_succ, pow_succ, pow_one]
    refine SemidirectProduct.ext ?_ (by simp [pow_succ, mul_assoc])
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, hphi_u, hphi_u2]; rfl
  have hpow3m : ∀ m : ℕ, (⟨g, u⟩ : Theorem26K s) ^ (3 * m) =
      ⟨normG ((Multiplicative.toAdd u).val % 3) g ^ m, (u ^ 3) ^ m⟩ := fun m ↦ by
    have hker3 : (⟨normG ((Multiplicative.toAdd u).val % 3) g, u ^ 3⟩ : Theorem26K s).right ∈
        (theorem26Phi s).ker := by
      rw [MonoidHom.mem_ker, map_pow, hphi_u, ← pow_mul, mul_comm, pow_mul, frobAutG_cube, one_pow]
    rw [pow_mul, hcube, SemidirectProduct.pow_of_mem_ker hker3]
  have hdvd_ord : 3 ^ s ∣ orderOf (⟨g, u⟩ : Theorem26K s) := by
    calc 3 ^ s = orderOf u := hordu.symm
      _ ∣ orderOf (⟨g, u⟩ : Theorem26K s) := orderOf_map_dvd SemidirectProduct.rightHom ⟨g, u⟩
  have hpowK : (⟨g, u⟩ : Theorem26K s) ^ (3 ^ s) =
      (⟨g, u⟩ : Theorem26K s) ^ (3 * 3 ^ (s - 1)) :=
    congrArg (fun n : ℕ ↦ (⟨g, u⟩ : Theorem26K s) ^ n) hpow'
  have hpowU : u ^ (3 ^ s) = u ^ (3 * 3 ^ (s - 1)) := congrArg (fun n : ℕ ↦ u ^ n) hpow'
  have hpowU' : u ^ (3 * 3 ^ (s - 1)) = 1 :=
    hpowU.symm.trans ((congrArg (u ^ ·) hordu.symm).trans (pow_orderOf_eq_one u))
  have hr : (Multiplicative.toAdd u).val % 3 = 1 ∨ (Multiplicative.toAdd u).val % 3 = 2 := by omega
  by_cases hnorm : normG ((Multiplicative.toAdd u).val % 3) g = 1
  · rw [ite_eq_left hnorm]
    have hpow1 : (⟨g, u⟩ : Theorem26K s) ^ (3 ^ s) = 1 := by
      rw [hpowK, hpow3m, hnorm, one_pow, ← pow_mul, hpowU']; rfl
    exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow1) hdvd_ord
  · rw [ite_eq_right hnorm]
    have hpow2 : (⟨g, u⟩ : Theorem26K s) ^ (2 * 3 ^ s) = 1 := by
      have hexp2 : 2 * 3 ^ s = 3 * (2 * 3 ^ (s - 1)) := by
        calc 2 * 3 ^ s = 2 * (3 * 3 ^ (s - 1)) := by rw [hpow']
          _ = 3 * (2 * 3 ^ (s - 1)) := by ring
      rw [congrArg (fun n : ℕ ↦ (⟨g, u⟩ : Theorem26K s) ^ n) hexp2, hpow3m, pow_mul,
        normG_sq_eq_one hr g, one_pow, ← pow_mul, mul_comm 2 (3 ^ (s - 1)), ← mul_assoc,
        pow_mul, hpowU', one_pow]; rfl
    have hpow_ne : (⟨g, u⟩ : Theorem26K s) ^ (3 ^ s) ≠ 1 := by
      rw [hpowK, hpow3m]; intro heq
      have hleft : normG ((Multiplicative.toAdd u).val % 3) g ^ (3 ^ (s - 1)) = 1 :=
        congrArg SemidirectProduct.left heq
      obtain ⟨k, hk⟩ := Odd.pow (by decide : Odd 3) (n := s - 1)
      rw [hk, pow_succ, pow_mul, normG_sq_eq_one hr g, one_pow, one_mul] at hleft
      exact hnorm hleft
    obtain ⟨c, hc⟩ := hdvd_ord
    have hdvd2 := orderOf_dvd_of_pow_eq_one hpow2; rw [hc] at hdvd2
    have hc2 : c ∣ 2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : 0 < 3) s)
      (by simpa [mul_comm] using hdvd2)
    rcases (Nat.prime_two.eq_one_or_self_of_dvd c hc2) with rfl | rfl
    · exfalso; apply hpow_ne; rw [← orderOf_dvd_iff_pow_eq_one, hc, mul_one]
    · rw [hc, mul_comm]

private lemma card_outside_ker_orderSlice {s : ℕ} (hs : 1 ≤ s) (d : ℕ) :
    Nat.card {k : Theorem26K s // k.right ∉ (theorem26Phi s).ker ∧ orderOf k = d} =
      if d = 3 ^ s ∨ d = 2 * 3 ^ s then 56 * 3 ^ (s - 1) else 0 := by
  classical
  let _ := Fintype.ofFinite Theorem26G
  let _ := Fintype.ofFinite (Theorem26H s)
  let _ := Fintype.ofFinite (Theorem26K s)
  have hnotker_card : Nat.card {u : Theorem26H s // u ∉ (theorem26Phi s).ker} =
      2 * 3 ^ (s - 1) := by
    have hpow := pow_three_eq_three_mul hs
    have hsum : Nat.card {u : Theorem26H s // u ∈ (theorem26Phi s).ker} +
        Nat.card {u : Theorem26H s // u ∉ (theorem26Phi s).ker} = Nat.card (Theorem26H s) := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact Finset.card_filter_add_card_filter_not _
    have hker := natCard_ker_theorem26Phi hs
    have hH : Nat.card (Theorem26H s) = 3 ^ s := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    omega
  have hord_mk : ∀ k : Theorem26K s, k.right ∉ (theorem26Phi s).ker →
      orderOf k = if normG ((Multiplicative.toAdd k.right).val % 3) k.left = 1
        then 3 ^ s else 2 * 3 ^ s := fun k hu ↦ by
    have hmk : (⟨k.left, k.right⟩ : Theorem26K s) = k := by cases k; rfl
    rw [← hmk]; exact orderOf_outside_ker hs k.left hu
  have hsigma : ∀ (P : Theorem26H s → Theorem26G → Prop),
      (∀ u, u ∉ (theorem26Phi s).ker → Nat.card {g : Theorem26G // P u g} = 28) →
      Nat.card (Σ u : {u : Theorem26H s // u ∉ (theorem26Phi s).ker},
        {g : Theorem26G // P u.1 g}) = 56 * 3 ^ (s - 1) := fun P hP ↦ by
    rw [Nat.card_sigma]
    simp_rw [fun u : {u : Theorem26H s // u ∉ (theorem26Phi s).ker} ↦ hP u.1 u.2,
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hnotker_card]; ring
  by_cases hd : d = 3 ^ s ∨ d = 2 * 3 ^ s
  · rw [ite_eq_left hd]
    have hne : 3 ^ s ≠ 2 * 3 ^ s := by
      have hpos : 0 < 3 ^ s := pow_pos (by decide : 0 < 3) s; omega
    rcases hd with rfl | rfl
    · let e : {k : Theorem26K s // k.right ∉ (theorem26Phi s).ker ∧ orderOf k = 3 ^ s} ≃
          Σ u : {u : Theorem26H s // u ∉ (theorem26Phi s).ker},
            {g : Theorem26G // normG ((Multiplicative.toAdd u.1).val % 3) g = 1} :=
        { toFun := fun k ↦ ⟨⟨k.1.right, k.2.1⟩, ⟨k.1.left, by
            have h := k.2.2; rw [hord_mk k.1 k.2.1] at h
            split_ifs at h with h1 <;> [exact h1; exact absurd h hne.symm]⟩⟩
          invFun := fun p ↦ ⟨⟨p.2.1, p.1.1⟩, p.1.2, by
            rw [orderOf_outside_ker hs p.2.1 p.1.2, ite_eq_left p.2.2]⟩
          left_inv := fun k ↦ by rcases k with ⟨⟨_, _⟩, _⟩; rfl
          right_inv := fun p ↦ by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl }
      rw [Nat.card_congr e]
      exact hsigma (fun u g ↦ normG ((Multiplicative.toAdd u).val % 3) g = 1) fun u hu ↦ by
        have hnot3 : ¬ 3 ∣ (Multiplicative.toAdd u).val := (mem_ker_theorem26Phi_iff u).not.mp hu
        exact natCard_normG_eq_one (by omega)
    · let e : {k : Theorem26K s // k.right ∉ (theorem26Phi s).ker ∧ orderOf k = 2 * 3 ^ s} ≃
          Σ u : {u : Theorem26H s // u ∉ (theorem26Phi s).ker},
            {g : Theorem26G // normG ((Multiplicative.toAdd u.1).val % 3) g ≠ 1} :=
        { toFun := fun k ↦ ⟨⟨k.1.right, k.2.1⟩, ⟨k.1.left, by
            have h := k.2.2; rw [hord_mk k.1 k.2.1] at h
            split_ifs at h with h1 <;> [exact absurd h hne; exact h1]⟩⟩
          invFun := fun p ↦ ⟨⟨p.2.1, p.1.1⟩, p.1.2, by
            rw [orderOf_outside_ker hs p.2.1 p.1.2, ite_eq_right p.2.2]⟩
          left_inv := fun k ↦ by rcases k with ⟨⟨_, _⟩, _⟩; rfl
          right_inv := fun p ↦ by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl }
      rw [Nat.card_congr e]
      refine hsigma (fun u g ↦ normG ((Multiplicative.toAdd u).val % 3) g ≠ 1) fun u hu ↦ ?_
      have hnot3 : ¬ 3 ∣ (Multiplicative.toAdd u).val := (mem_ker_theorem26Phi_iff u).not.mp hu
      have hsum : Nat.card {g : Theorem26G // normG ((Multiplicative.toAdd u).val % 3) g = 1} +
          Nat.card {g : Theorem26G // normG ((Multiplicative.toAdd u).val % 3) g ≠ 1} =
            Nat.card Theorem26G := by
        simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
        exact Finset.card_filter_add_card_filter_not _
      rw [natCard_normG_eq_one (by omega), natCard_theorem26G] at hsum; omega
  · rw [ite_eq_right hd]; push Not at hd
    exact @Nat.card_of_isEmpty _ ⟨fun k ↦ by
      have h := k.2.2; rw [hord_mk k.1 k.2.1] at h
      split_ifs at h with h1
      · exact hd.1 h.symm
      · exact hd.2 h.symm⟩

/-- Exact order type of $K = G \rtimes_\varphi H$ for every $s \ge 1$ and every $d \in \mathbb{N}$:
$o_K(d) = o_{G \times C_{3^{s-1}}}(d) +
(56 \cdot 3^{s-1}\text{ if }d \in \{3^s, 2 \cdot 3^s\}\text{ else }0)$. -/
theorem orderType_theorem26K {s : ℕ} (hs : 1 ≤ s) (d : ℕ) :
    Monoid.orderType (Theorem26K s) d =
      Monoid.orderType (Theorem26G × Theorem26H (s - 1)) d +
        if d = 3 ^ s ∨ d = 2 * 3 ^ s then 56 * 3 ^ (s - 1) else 0 := by
  classical
  let _ := Fintype.ofFinite (Theorem26K s)
  rw [Monoid.orderType_def, Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← Finset.card_filter_add_card_filter_not
      (fun k : Theorem26K s ↦ k.right ∈ (theorem26Phi s).ker)]
  have h1 : ((Finset.univ.filter fun k : Theorem26K s ↦
        k ∈ Monoid.orderSlice d (Theorem26K s)).filter
      fun k : Theorem26K s ↦ k.right ∈ (theorem26Phi s).ker).card =
      Monoid.orderType (Theorem26G × Theorem26H (s - 1)) d := by
    rw [Finset.filter_filter, ← card_ker_piece_orderSlice hs d, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    exact congrArg Finset.card
      (Finset.filter_congr fun k _ ↦ by rw [Monoid.mem_orderSlice_iff, and_comm])
  have h2 : ((Finset.univ.filter fun k : Theorem26K s ↦
        k ∈ Monoid.orderSlice d (Theorem26K s)).filter
      fun k : Theorem26K s ↦ ¬ k.right ∈ (theorem26Phi s).ker).card =
      if d = 3 ^ s ∨ d = 2 * 3 ^ s then 56 * 3 ^ (s - 1) else 0 := by
    rw [Finset.filter_filter, ← card_outside_ker_orderSlice hs d, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    exact congrArg Finset.card
      (Finset.filter_congr fun k _ ↦ by rw [Monoid.mem_orderSlice_iff, and_comm])
  rw [h1, h2]

/-- Closed-form order type of $K = G \rtimes_\varphi H$ for $s \ge 2$ (Theorem 2.6(iii)). -/
theorem orderType_theorem26K_of_two_le {s : ℕ} (hs : 2 ≤ s) (d : ℕ) :
    Monoid.orderType (Theorem26K s) d =
      if d = 1 then 1
      else if d = 2 then 7
      else if d = 7 then 48
      else if ∃ i ∈ Finset.Icc 1 (s - 1), d = 3 ^ i then 2 * (d / 3)
      else if ∃ i ∈ Finset.Icc 1 (s - 1), d = 2 * 3 ^ i then 14 * (d / 6)
      else if ∃ i ∈ Finset.Icc 1 (s - 1), d = 7 * 3 ^ i then 96 * (d / 21)
      else if d = 3 ^ s ∨ d = 2 * 3 ^ s then 56 * 3 ^ (s - 1)
      else 0 := by
  rw [orderType_theorem26K (by omega) d, orderType_theorem26G_prod_H (s - 1) d]
  by_cases hd : d = 3 ^ s ∨ d = 2 * 3 ^ s
  · rw [ite_eq_left hd]
    have h9 : 9 ≤ 3 ^ s := (by norm_num : 9 = 3 ^ 2) ▸ Nat.pow_le_pow_right (by decide : 1 ≤ 3) hs
    have hd_ge : 3 ^ s ≤ d := by rcases hd with rfl | rfl <;> omega
    have hnot1 : ¬ ∃ i ∈ Finset.Icc 1 (s - 1), d = 3 ^ i := by
      rintro ⟨i, hi, rfl⟩
      have := Nat.pow_lt_pow_right (by decide : 1 < 3)
        (by have := (Finset.mem_Icc.mp hi).2; omega : i < s); omega
    have hnot2 : ¬ ∃ i ∈ Finset.Icc 1 (s - 1), d = 2 * 3 ^ i := by
      rintro ⟨i, hi, hdi⟩
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (Finset.mem_Icc.mp hi).2
      have hpow := pow_three_eq_three_mul (by omega : 1 ≤ s); omega
    have hnot7 : ¬ ∃ i ∈ Finset.Icc 1 (s - 1), d = 7 * 3 ^ i := by
      rintro ⟨i, _, hdi⟩
      rcases hd with rfl | rfl
      · exact not_seven_dvd_pow_three s ⟨3 ^ i, by omega⟩
      · exact not_seven_dvd_two_mul_pow_three s ⟨3 ^ i, by omega⟩
    simp only [show d ≠ 1 by omega, show d ≠ 2 by omega, show d ≠ 7 by omega,
      hnot1, hnot2, hnot7, ↓reduceIte, zero_add]
  · rw [ite_eq_right hd, add_zero]

/-! ### 4. Weak Domination, Failure of Strong Domination, and Small-Group Table -/

private lemma countP_le_iff_lt_getElem {l : List ℕ} (hp : l.Pairwise (· ≤ ·)) (m i : ℕ)
    (hi : i < l.length) : l.countP (· ≤ m) ≤ i ↔ m < l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    by_cases ham : a ≤ m
    · rw [ite_eq_left ham]; cases i with
      | zero => simp only [List.getElem_cons_zero]; omega
      | succ k =>
        simp only [List.getElem_cons_succ, List.length_cons] at hi ⊢
        have := ih hp.of_cons k (by omega); omega
    · rw [ite_eq_right ham]
      have hxs0 : xs.countP (· ≤ m) = 0 := List.countP_eq_zero.mpr fun y hy ↦ by
        have := List.rel_of_pairwise_cons hp hy; simp only [decide_eq_true_eq]; omega
      rw [hxs0, add_zero]; simp only [Nat.zero_le, true_iff]; cases i with
      | zero => simp only [List.getElem_cons_zero]; omega
      | succ k =>
        simp only [List.getElem_cons_succ, List.length_cons] at hi ⊢
        have := List.rel_of_pairwise_cons hp (List.getElem_mem (by omega) : xs[k] ∈ xs); omega

private lemma forall₂_ge_of_pairwise_of_countP_le {l₁ l₂ : List ℕ}
    (hp₁ : l₁.Pairwise (· ≤ ·)) (hp₂ : l₂.Pairwise (· ≤ ·)) (hlen : l₁.length = l₂.length)
    (hcnt : ∀ m : ℕ, l₁.countP (· ≤ m) ≤ l₂.countP (· ≤ m)) :
    List.Forall₂ (· ≥ ·) l₁ l₂ := by
  rw [List.forall₂_iff_get]; refine ⟨hlen, fun i hi₁ hi₂ ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have h1 := (countP_le_iff_lt_getElem hp₁ l₁[i] i hi₁).not.mpr (Nat.lt_irrefl _)
  have h2 := (countP_le_iff_lt_getElem hp₂ l₁[i] i hi₂).mpr hlt
  have h3 := hcnt l₁[i]; omega

private lemma countP_orderSequence_le_eq_sum {G : Type*} [Group G] [Finite G] (m : ℕ) :
    (Group.orderSequence G).countP (· ≤ m) =
      ∑ d ∈ Finset.range (m + 1), Monoid.orderType G d := by
  classical
  let _ := Fintype.ofFinite G
  rw [Group.orderSequence_def, ← Multiset.coe_countP, Multiset.sort_eq, Multiset.countP_map,
    ← Finset.filter_val, Finset.card_val]
  have hbij : (Finset.univ.filter fun g : G ↦ orderOf g ≤ m).card =
      ∑ d ∈ Finset.range (m + 1), (Finset.univ.filter fun g : G ↦ orderOf g = d).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_range]
      exact ⟨fun h ↦ ⟨orderOf g, Nat.lt_succ_of_le h, rfl⟩, fun ⟨d, hd, hord⟩ ↦ by omega⟩
    · intro d₁ _ d₂ _ hne; exact Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦
        hne ((Finset.mem_filter.mp hg₁).2.symm.trans (Finset.mem_filter.mp hg₂).2)
  rw [hbij]; refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Monoid.orderType_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext g; simp [Monoid.mem_orderSlice_iff]

private lemma not_pow_three_eq_two_mul (i k : ℕ) : 3 ^ i ≠ 2 * 3 ^ k :=
  fun h ↦ not_two_dvd_pow_three i ⟨3 ^ k, h⟩

private lemma not_pow_three_eq_seven_mul (i k : ℕ) : 3 ^ i ≠ 7 * 3 ^ k :=
  fun h ↦ not_seven_dvd_pow_three i ⟨3 ^ k, h⟩

private lemma not_two_mul_pow_three_eq_seven_mul (i k : ℕ) : 2 * 3 ^ i ≠ 7 * 3 ^ k :=
  fun h ↦ not_two_dvd_seven_mul_pow_three k ⟨3 ^ i, h.symm⟩

private lemma exists_Icc_pred_iff {s d : ℕ} (f : ℕ → ℕ) (hne : d ≠ f s) :
    (∃ i ∈ Finset.Icc 1 s, d = f i) ↔ (∃ i ∈ Finset.Icc 1 (s - 1), d = f i) := by
  simp only [Finset.mem_Icc]
  refine ⟨fun ⟨i, hi, hdi⟩ ↦ ?_, fun ⟨i, hi, hdi⟩ ↦ ⟨i, ⟨hi.1, by omega⟩, hdi⟩⟩
  rcases eq_or_ne i s with rfl | h
  · exact absurd hdi hne
  · exact ⟨i, ⟨hi.1, by omega⟩, hdi⟩

/-- Weak domination $\mathrm{os}(G \times H) \ge \mathrm{os}(K)$ for $s \ge 2$. -/
theorem osDominates_theorem26G_prod_H_K {s : ℕ} (hs : 2 ≤ s) :
    Group.osDominates (Theorem26G × Theorem26H s) (Theorem26K s) := by
  refine ⟨by rw [natCard_theorem26G_prod_H, natCard_theorem26K], ?_⟩
  refine forall₂_ge_of_pairwise_of_countP_le
    (Group.pairwise_orderSequence _) (Group.pairwise_orderSequence _)
    (by rw [Group.length_orderSequence, Group.length_orderSequence,
      natCard_theorem26G_prod_H, natCard_theorem26K]) fun m ↦ ?_
  rw [countP_orderSequence_le_eq_sum, countP_orderSequence_le_eq_sum]
  have hpow_pos : 0 < 3 ^ s := pow_pos (by decide : 0 < 3) s
  have hpow_eq := pow_three_eq_three_mul (by omega : 1 ≤ s)
  have h9 : 9 ≤ 3 ^ s := (by norm_num : 9 = 3 ^ 2) ▸ Nat.pow_le_pow_right (by decide : 1 ≤ 3) hs
  have hlt_pow : ∀ i ∈ Finset.Icc 1 (s - 1), 3 ^ i < 3 ^ s := fun i hi ↦
    Nat.pow_lt_pow_right (by decide : 1 < 3) (by have := (Finset.mem_Icc.mp hi).2; omega)
  have hdiff : ∀ d : ℕ, d ∉ ({3 ^ s, 2 * 3 ^ s, 7 * 3 ^ s} : Finset ℕ) →
      Monoid.orderType (Theorem26G × Theorem26H s) d = Monoid.orderType (Theorem26K s) d := by
    intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    rw [orderType_theorem26G_prod_H s d, orderType_theorem26K_of_two_le hs d,
      ite_eq_right (not_or.mpr ⟨hd.1, hd.2.1⟩)]
    simp only [exists_Icc_pred_iff (fun i ↦ 3 ^ i) hd.1,
      exists_Icc_pred_iff (fun i ↦ 2 * 3 ^ i) hd.2.1,
      exists_Icc_pred_iff (fun i ↦ 7 * 3 ^ i) hd.2.2]
  have hs_mem : s ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hvalGH_1 : Monoid.orderType (Theorem26G × Theorem26H s) (3 ^ s) = 2 * 3 ^ (s - 1) := by
    rw [orderType_theorem26G_prod_H, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left ⟨s, hs_mem, rfl⟩, show 3 ^ s / 3 = 3 ^ (s - 1) by omega]
  have hvalGH_2 : Monoid.orderType (Theorem26G × Theorem26H s) (2 * 3 ^ s) = 14 * 3 ^ (s - 1) := by
    rw [orderType_theorem26G_prod_H, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (fun ⟨i, _, hi⟩ ↦ not_pow_three_eq_two_mul i s hi.symm),
      ite_eq_left ⟨s, hs_mem, rfl⟩, show 2 * 3 ^ s / 6 = 3 ^ (s - 1) by omega]
  have hvalGH_7 : Monoid.orderType (Theorem26G × Theorem26H s) (7 * 3 ^ s) = 96 * 3 ^ (s - 1) := by
    rw [orderType_theorem26G_prod_H, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (fun ⟨i, _, hi⟩ ↦ not_pow_three_eq_seven_mul i s hi.symm),
      ite_eq_right (fun ⟨i, _, hi⟩ ↦ not_two_mul_pow_three_eq_seven_mul i s hi.symm),
      ite_eq_left ⟨s, hs_mem, rfl⟩, show 7 * 3 ^ s / 21 = 3 ^ (s - 1) by omega]
  have hvalK_1 : Monoid.orderType (Theorem26K s) (3 ^ s) = 56 * 3 ^ (s - 1) := by
    rw [orderType_theorem26K_of_two_le hs, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (fun ⟨i, hi, hdi⟩ ↦ (hlt_pow i hi).ne' hdi),
      ite_eq_right (fun ⟨i, _, hdi⟩ ↦ not_pow_three_eq_two_mul s i hdi),
      ite_eq_right (fun ⟨i, _, hdi⟩ ↦ not_pow_three_eq_seven_mul s i hdi), ite_eq_left (Or.inl rfl)]
  have hvalK_2 : Monoid.orderType (Theorem26K s) (2 * 3 ^ s) = 56 * 3 ^ (s - 1) := by
    rw [orderType_theorem26K_of_two_le hs, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (fun ⟨i, _, hdi⟩ ↦ not_pow_three_eq_two_mul i s hdi.symm),
      ite_eq_right (fun ⟨i, hi, hdi⟩ ↦ by have := hlt_pow i hi; omega),
      ite_eq_right (fun ⟨i, _, hdi⟩ ↦ not_two_mul_pow_three_eq_seven_mul s i hdi),
      ite_eq_left (Or.inr rfl)]
  have hvalK_7 : Monoid.orderType (Theorem26K s) (7 * 3 ^ s) = 0 := by
    rw [orderType_theorem26K_of_two_le hs, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (fun ⟨i, _, hdi⟩ ↦ not_pow_three_eq_seven_mul i s hdi.symm),
      ite_eq_right (fun ⟨i, _, hdi⟩ ↦ not_two_mul_pow_three_eq_seven_mul i s hdi.symm),
      ite_eq_right (fun ⟨i, hi, hdi⟩ ↦ by have := hlt_pow i hi; omega), ite_eq_right (by omega)]
  have hsum_split : ∀ (f : ℕ → ℕ), ∑ d ∈ Finset.range (m + 1), f d =
      (∑ d ∈ (Finset.range (m + 1)).filter
        (fun d ↦ d ∉ ({3 ^ s, 2 * 3 ^ s, 7 * 3 ^ s} : Finset ℕ)), f d) +
      (if 3 ^ s ≤ m then f (3 ^ s) else 0) + (if 2 * 3 ^ s ≤ m then f (2 * 3 ^ s) else 0) +
      (if 7 * 3 ^ s ≤ m then f (7 * 3 ^ s) else 0) := fun f ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1))
      (fun d ↦ d ∉ ({3 ^ s, 2 * 3 ^ s, 7 * 3 ^ s} : Finset ℕ))]
    simp only [not_not, add_assoc]; congr 1
    have hfilt : (Finset.range (m + 1)).filter
        (fun d ↦ d ∈ ({3 ^ s, 2 * 3 ^ s, 7 * 3 ^ s} : Finset ℕ)) =
        (if 3 ^ s ≤ m then {3 ^ s} else ∅) ∪ ((if 2 * 3 ^ s ≤ m then {2 * 3 ^ s} else ∅) ∪
          (if 7 * 3 ^ s ≤ m then {7 * 3 ^ s} else ∅)) := by
      ext d; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_union]; split_ifs <;> simp <;> omega
    rw [hfilt, Finset.sum_union, Finset.sum_union]
    · congr 1 <;> [skip; congr 1] <;> split_ifs <;> simp
    · split_ifs <;> simp
    · split_ifs <;> simp
  have hcommon :
      (∑ d ∈ (Finset.range (m + 1)).filter
        (fun d ↦ d ∉ ({3 ^ s, 2 * 3 ^ s, 7 * 3 ^ s} : Finset ℕ)),
        Monoid.orderType (Theorem26G × Theorem26H s) d) =
      ∑ d ∈ (Finset.range (m + 1)).filter
        (fun d ↦ d ∉ ({3 ^ s, 2 * 3 ^ s, 7 * 3 ^ s} : Finset ℕ)),
        Monoid.orderType (Theorem26K s) d :=
    Finset.sum_congr rfl fun d hd ↦ hdiff d (Finset.mem_filter.mp hd).2
  rw [hsum_split (Monoid.orderType (Theorem26G × Theorem26H s)),
    hsum_split (Monoid.orderType (Theorem26K s)),
    hcommon, hvalGH_1, hvalGH_2, hvalGH_7, hvalK_1, hvalK_2, hvalK_7]
  split_ifs <;> omega

/-- $|M_6(G \times H)| = 7 \cdot (3^s - 1)$ for every $s \ge 0$. -/
theorem natCard_six_dvd_prod_GH (s : ℕ) :
    Nat.card {x : Theorem26G × Theorem26H s // 6 ∣ orderOf x} = 7 * (3 ^ s - 1) := by
  classical
  let _ := Fintype.ofFinite (Theorem26H s)
  have hiff : ∀ p : Theorem26G × Theorem26H s, 6 ∣ orderOf p ↔ orderOf p.1 = 2 ∧ p.2 ≠ 1 := by
    intro ⟨g, u⟩; rw [orderOf_prod_GH]
    obtain ⟨k, _, hord_u⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (orderOf_theorem26H_dvd_pow s u)
    rcases orderOf_theorem26G_cases g with h1 | h2 | h7
    · rw [h1, one_mul, hord_u]
      exact ⟨fun h6 ↦ absurd (dvd_trans (by decide : 2 ∣ 6) h6) (not_two_dvd_pow_three k),
        fun h ↦ absurd h.1 (by decide)⟩
    · rw [h2, hord_u]; cases k with
      | zero =>
        rw [pow_zero, mul_one]; have hu1 : u = 1 := orderOf_eq_one_iff.mp (by simpa using hord_u)
        exact ⟨fun h6 ↦ absurd h6 (by decide), fun h ↦ absurd hu1 h.2⟩
      | succ m =>
        have hu1 : u ≠ 1 := fun h1 ↦ by
          rw [h1, orderOf_one] at hord_u
          exact absurd hord_u.symm (Nat.one_lt_pow (Nat.succ_ne_zero m) (by decide : 1 < 3)).ne'
        exact ⟨fun _ ↦ ⟨rfl, hu1⟩, fun _ ↦ ⟨3 ^ m, by rw [pow_succ']; ring⟩⟩
    · rw [h7, hord_u]
      exact ⟨fun h6 ↦ absurd (dvd_trans (by decide : 2 ∣ 6) h6)
        (not_two_dvd_seven_mul_pow_three k), fun h ↦ absurd h.1 (by decide)⟩
  let e : {x : Theorem26G × Theorem26H s // 6 ∣ orderOf x} ≃
      Monoid.orderSlice 2 Theorem26G × {u : Theorem26H s // u ≠ 1} :=
    { toFun := fun x ↦ ⟨⟨x.1.1, ((hiff x.1).mp x.2).1⟩, ⟨x.1.2, ((hiff x.1).mp x.2).2⟩⟩
      invFun := fun q ↦ ⟨(q.1.1, q.2.1), (hiff (q.1.1, q.2.1)).mpr ⟨q.1.2, q.2.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hfilt : (Finset.univ.filter fun u : Theorem26H s ↦ u ≠ 1) = Finset.univ.erase 1 := by
    ext u; simp
  rw [Nat.card_congr e, Nat.card_prod, ← Monoid.orderType_def, orderType_theorem26G,
    Nat.card_eq_fintype_card, Fintype.card_subtype, hfilt,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; simp

/-- $|M_6(K)| = 7 \cdot (3^{s+1} - 1)$ for every $s \ge 1$. -/
theorem natCard_six_dvd_K {s : ℕ} (hs : 1 ≤ s) :
    Nat.card {x : Theorem26K s // 6 ∣ orderOf x} = 7 * (3 ^ (s + 1) - 1) := by
  classical
  let _ := Fintype.ofFinite (Theorem26K s)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_filter_add_card_filter_not
    (fun k : Theorem26K s ↦ k.right ∈ (theorem26Phi s).ker)]
  have h1 : ((Finset.univ.filter fun k : Theorem26K s ↦ 6 ∣ orderOf k).filter
        fun k : Theorem26K s ↦ k.right ∈ (theorem26Phi s).ker).card = 7 * (3 ^ (s - 1) - 1) := by
    let e : {k : Theorem26K s // 6 ∣ orderOf k ∧ k.right ∈ (theorem26Phi s).ker} ≃
        {x : Theorem26G × Theorem26H (s - 1) // 6 ∣ orderOf x} :=
      { toFun := fun k ↦ ⟨(k.1.left, kerMulEquivPred hs ⟨k.1.right, k.2.2⟩), by
          rw [← orderOf_ker_pair_eq hs]; exact k.2.1⟩
        invFun := fun x ↦ ⟨⟨x.1.1, ((kerMulEquivPred hs).symm x.1.2).1⟩, by
          rw [orderOf_ker_pair_eq hs, (kerMulEquivPred hs).apply_symm_apply]; exact x.2,
          ((kerMulEquivPred hs).symm x.1.2).2⟩
        left_inv := fun k ↦ Subtype.ext (SemidirectProduct.ext rfl
          (congrArg Subtype.val ((kerMulEquivPred hs).symm_apply_apply ⟨k.1.right, k.2.2⟩)))
        right_inv := fun x ↦ Subtype.ext (Prod.ext rfl
          ((kerMulEquivPred hs).apply_symm_apply x.1.2)) }
    rw [Finset.filter_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      Nat.card_congr e, natCard_six_dvd_prod_GH]
  have h2 : ((Finset.univ.filter fun k : Theorem26K s ↦ 6 ∣ orderOf k).filter
        fun k : Theorem26K s ↦ ¬ k.right ∈ (theorem26Phi s).ker).card = 56 * 3 ^ (s - 1) := by
    have heq : (Finset.univ.filter fun k : Theorem26K s ↦
          6 ∣ orderOf k ∧ k.right ∉ (theorem26Phi s).ker) =
        Finset.univ.filter fun k : Theorem26K s ↦
          k.right ∉ (theorem26Phi s).ker ∧ orderOf k = 2 * 3 ^ s := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rcases k with ⟨g, u⟩
      refine ⟨fun ⟨h6, hnot⟩ ↦ ⟨hnot, ?_⟩, fun ⟨hnot, hord⟩ ↦ ⟨?_, hnot⟩⟩
      · rw [orderOf_outside_ker hs g hnot] at h6 ⊢
        by_cases hnorm : normG ((Multiplicative.toAdd u).val % 3) g = 1
        · rw [ite_eq_left hnorm] at h6
          exact absurd (dvd_trans (by decide : 2 ∣ 6) h6) (not_two_dvd_pow_three s)
        · rw [ite_eq_right hnorm]
      · rw [hord]; have hpow := pow_three_eq_three_mul hs; exact ⟨3 ^ (s - 1), by omega⟩
    rw [Finset.filter_filter, heq, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      card_outside_ker_orderSlice hs (2 * 3 ^ s), ite_eq_left (Or.inr rfl)]
  rw [h1, h2]
  have hpow1 : 3 ^ (s + 1) = 9 * 3 ^ (s - 1) := by rw [pow_succ', pow_three_eq_three_mul hs]; ring
  have hpos : 1 ≤ 3 ^ (s - 1) := Nat.one_le_pow _ _ (by decide)
  omega

/-- **Theorem 2.6(iii)**: For every $s \ge 2$, $\mathrm{os}(G \times H)$ weakly dominates
$\mathrm{os}(K)$, while $|M_6(G \times H)| = 7(3^s - 1) < 7(3^{s+1} - 1) = |M_6(K)|$, so
$\mathrm{os}(G \times H)$ does not strongly dominate $\mathrm{os}(K)$. -/
theorem theorem26_iii {s : ℕ} (hs : 2 ≤ s) :
    (∀ d : ℕ, Monoid.orderType (Theorem26G × Theorem26H s) d =
      if d = 1 then 1 else if d = 2 then 7 else if d = 7 then 48
      else if ∃ i ∈ Finset.Icc 1 s, d = 3 ^ i then 2 * (d / 3)
      else if ∃ i ∈ Finset.Icc 1 s, d = 2 * 3 ^ i then 14 * (d / 6)
      else if ∃ i ∈ Finset.Icc 1 s, d = 7 * 3 ^ i then 96 * (d / 21) else 0) ∧
    (∀ d : ℕ, Monoid.orderType (Theorem26K s) d =
      if d = 1 then 1 else if d = 2 then 7 else if d = 7 then 48
      else if ∃ i ∈ Finset.Icc 1 (s - 1), d = 3 ^ i then 2 * (d / 3)
      else if ∃ i ∈ Finset.Icc 1 (s - 1), d = 2 * 3 ^ i then 14 * (d / 6)
      else if ∃ i ∈ Finset.Icc 1 (s - 1), d = 7 * 3 ^ i then 96 * (d / 21)
      else if d = 3 ^ s ∨ d = 2 * 3 ^ s then 56 * 3 ^ (s - 1) else 0) ∧
    Group.osDominates (Theorem26G × Theorem26H s) (Theorem26K s) ∧
    Nat.card {x : Theorem26G × Theorem26H s // 6 ∣ orderOf x} = 7 * (3 ^ s - 1) ∧
    Nat.card {x : Theorem26K s // 6 ∣ orderOf x} = 7 * (3 ^ (s + 1) - 1) ∧
    ¬ Group.osStronglyDominates (Theorem26G × Theorem26H s) (Theorem26K s) := by
  refine ⟨orderType_theorem26G_prod_H s, orderType_theorem26K_of_two_le hs,
    osDominates_theorem26G_prod_H_K hs, natCard_six_dvd_prod_GH s,
    natCard_six_dvd_K (by omega), Group.not_osStronglyDominates_of_orderMultipleCount_lt
      (by rw [natCard_theorem26G_prod_H, natCard_theorem26K]) (d := 6) ?_⟩
  rw [natCard_six_dvd_prod_GH s, natCard_six_dvd_K (by omega)]
  have := Nat.pow_lt_pow_right (by decide : 1 < 3) (by omega : s < s + 1)
  have := Nat.one_le_pow s 3 (by decide); omega

private lemma table_lookup_eq {f : ℕ → ℕ} : ∀ (xs : List (ℕ × ℕ)) (d : ℕ),
    (∀ p ∈ xs, f p.1 = p.2) → ((∀ p ∈ xs, d ≠ p.1) → f d = 0) →
    f d = xs.foldr (fun p acc ↦ if d = p.1 then p.2 else acc) 0
  | [], d, _, h0 => h0 (by simp)
  | (k, v) :: xs, d, hval, h0 => by
    simp only [List.foldr_cons]; rcases eq_or_ne d k with rfl | hne
    · rw [ite_eq_left rfl]; exact hval (d, v) (List.mem_cons_self ..)
    · rw [ite_eq_right hne]
      exact table_lookup_eq xs d (fun p hp ↦ hval p (List.mem_cons_of_mem _ hp))
        (fun hy ↦ h0 fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hne) (hy p))

/-- Small-group table entry for $s = 1$: $|G \times H| = |K| = 168$,
$\mathrm{os}(G \times H) = ((1, 1), (2, 7), (3, 2), (6, 14), (7, 48), (21, 96))$, and
$\mathrm{os}(K) = ((1, 1), (2, 7), (3, 56), (6, 56), (7, 48))$. -/
theorem theorem26_table_s1 :
    Nat.card (Theorem26G × Theorem26H 1) = 168 ∧ Nat.card (Theorem26K 1) = 168 ∧
    (∀ d : ℕ, Monoid.orderType (Theorem26G × Theorem26H 1) d =
      if d = 1 then 1 else if d = 2 then 7 else if d = 3 then 2
      else if d = 6 then 14 else if d = 7 then 48 else if d = 21 then 96 else 0) ∧
    (∀ d : ℕ, Monoid.orderType (Theorem26K 1) d =
      if d = 1 then 1 else if d = 2 then 7 else if d = 3 then 56
      else if d = 6 then 56 else if d = 7 then 48 else 0) := by
  have hemp : Finset.Icc 1 (1 - 1) = ∅ := Finset.Icc_eq_empty_of_lt (by decide : 0 < 1)
  refine ⟨by rw [natCard_theorem26G_prod_H]; norm_num, by rw [natCard_theorem26K]; norm_num,
    fun d ↦ table_lookup_eq [(1, 1), (2, 7), (3, 2), (6, 14), (7, 48), (21, 96)] d
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            (rw [orderType_theorem26G_prod_H, Finset.Icc_self]; decide))
      (fun hy ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hy; rw [orderType_theorem26G_prod_H, Finset.Icc_self]; simp [hy]),
    fun d ↦ table_lookup_eq [(1, 1), (2, 7), (3, 56), (6, 56), (7, 48)] d
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
            (rw [orderType_theorem26K le_rfl, orderType_theorem26G_prod_H]; decide))
      (fun hy ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hy; rw [orderType_theorem26K le_rfl, orderType_theorem26G_prod_H, hemp]
                   simp [hy])⟩

/-- Small-group table entry for $s = 2$: $|G \times H| = |K| = 504$,
$\mathrm{os}(G \times H) = ((1, 1), (2, 7), (3, 2), (6, 14), (7, 48), (9, 6), (18, 42),
(21, 96), (63, 288))$, and
$\mathrm{os}(K) = ((1, 1), (2, 7), (3, 2), (6, 14), (7, 48), (9, 168), (18, 168), (21, 96))$. -/
theorem theorem26_table_s2 :
    Nat.card (Theorem26G × Theorem26H 2) = 504 ∧ Nat.card (Theorem26K 2) = 504 ∧
    (∀ d : ℕ, Monoid.orderType (Theorem26G × Theorem26H 2) d =
      if d = 1 then 1 else if d = 2 then 7 else if d = 3 then 2
      else if d = 6 then 14 else if d = 7 then 48 else if d = 9 then 6
      else if d = 18 then 42 else if d = 21 then 96 else if d = 63 then 288 else 0) ∧
    (∀ d : ℕ, Monoid.orderType (Theorem26K 2) d =
      if d = 1 then 1 else if d = 2 then 7 else if d = 3 then 2
      else if d = 6 then 14 else if d = 7 then 48 else if d = 9 then 168
      else if d = 18 then 168 else if d = 21 then 96 else 0) := by
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hIcc1 : Finset.Icc 1 (2 - 1) = {1} := by decide
  refine ⟨by rw [natCard_theorem26G_prod_H]; norm_num,
    by rw [natCard_theorem26K]; norm_num, fun d ↦ ?_, fun d ↦ ?_⟩
  · refine table_lookup_eq
      [(1, 1), (2, 7), (3, 2), (6, 14), (7, 48), (9, 6), (18, 42), (21, 96), (63, 288)] d
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            (rw [orderType_theorem26G_prod_H, hIcc2]; decide))
      fun hy ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hy; rw [orderType_theorem26G_prod_H, hIcc2]; simp [hy]
  · refine table_lookup_eq
      [(1, 1), (2, 7), (3, 2), (6, 14), (7, 48), (9, 168), (18, 168), (21, 96)] d
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            (rw [orderType_theorem26K_of_two_le le_rfl, hIcc1]; decide))
      fun hy ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hy; rw [orderType_theorem26K_of_two_le le_rfl, hIcc1]; simp [hy]

/-- Small-group table entry for $s = 3$: $|G \times H| = |K| = 1512$,
$\mathrm{os}(G \times H) = ((1, 1), (2, 7), (3, 2), (6, 14), (7, 48), (9, 6), (18, 42),
(21, 96), (27, 18), (54, 126), (63, 288), (189, 864))$, and
$\mathrm{os}(K) = ((1, 1), (2, 7), (3, 2), (6, 14), (7, 48), (9, 6), (18, 42), (21, 96),
(27, 504), (54, 504), (63, 288))$. -/
theorem theorem26_table_s3 :
    Nat.card (Theorem26G × Theorem26H 3) = 1512 ∧ Nat.card (Theorem26K 3) = 1512 ∧
    (∀ d : ℕ, Monoid.orderType (Theorem26G × Theorem26H 3) d =
      if d = 1 then 1 else if d = 2 then 7 else if d = 3 then 2
      else if d = 6 then 14 else if d = 7 then 48 else if d = 9 then 6
      else if d = 18 then 42 else if d = 21 then 96 else if d = 27 then 18
      else if d = 54 then 126 else if d = 63 then 288 else if d = 189 then 864 else 0) ∧
    (∀ d : ℕ, Monoid.orderType (Theorem26K 3) d =
      if d = 1 then 1 else if d = 2 then 7 else if d = 3 then 2
      else if d = 6 then 14 else if d = 7 then 48 else if d = 9 then 6
      else if d = 18 then 42 else if d = 21 then 96 else if d = 27 then 504
      else if d = 54 then 504 else if d = 63 then 288 else 0) := by
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hIcc2 : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  refine ⟨by rw [natCard_theorem26G_prod_H]; norm_num,
    by rw [natCard_theorem26K]; norm_num, fun d ↦ ?_, fun d ↦ ?_⟩
  · refine table_lookup_eq [(1, 1), (2, 7), (3, 2), (6, 14), (7, 48), (9, 6),
      (18, 42), (21, 96), (27, 18), (54, 126), (63, 288), (189, 864)] d
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            (rw [orderType_theorem26G_prod_H, hIcc3]; decide))
      fun hy ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hy; rw [orderType_theorem26G_prod_H, hIcc3]; simp [hy]
  · refine table_lookup_eq [(1, 1), (2, 7), (3, 2), (6, 14), (7, 48), (9, 6),
      (18, 42), (21, 96), (27, 504), (54, 504), (63, 288)] d
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            (rw [orderType_theorem26K_of_two_le (by decide : 2 ≤ 3), hIcc2]; decide))
      fun hy ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hy; rw [orderType_theorem26K_of_two_le (by decide : 2 ≤ 3), hIcc2]; simp [hy]

end Papers.arxiv_2610_24950
