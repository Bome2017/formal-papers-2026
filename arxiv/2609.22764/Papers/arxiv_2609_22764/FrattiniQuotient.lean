module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Gong, Yuan Lu, Yong Yang, Michael
   Ruofan Zeng, "On Intersections of System Normalizers", arXiv:2609.22764,
   https://arxiv.org/abs/2609.22764v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22764.GroupConstruction
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Frattini

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNormal
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Frattini Subgroup and Quotient System Normalizers of $G_{m,q}$

This module formalizes Section 3.2 of Ting Gong, Yuan Lu, Yong Yang, and Michael Ruofan Zeng,
*"On Intersections of System Normalizers"* (`arXiv:2609.22764`):

1. **Vertical translation subgroup and quotient structure (`BGroup`, `quotientLSubMulEquiv`)**:
   We prove $L = \{\tau_{(\mathbf{0}, z)} : z \in F\} \trianglelefteq G_{m,F}$ of order $|F|$,
   construct $B_{m,F} = \mathsf{X} \rtimes \langle -I_{\mathsf{X}} \rangle$, and establish the
   explicit isomorphism $G_{m,F} / L \simeq^* B_{m,F} \times U$ (`quotientLSubMulEquiv`).
2. **Commutator and Frattini containment (`lem_commutator`, `lem_commutator_primePow`)**:
   For $m \ge 1$ and $2 \ne 0$, $P' = L \le \Phi(G_{m,F})$.
3. **Frattini subgroup of $G_{m,F}$ and $Q_{m,F}$ (`prop_frattini`, `prop_frattini_primePow`)**:
   Using the $\mathbb{F}_p$-coordinate functionals on $\mathsf{X}$, we show $\Phi(Q_{m,F}) = 1$
   and $\Phi(G_{m,F}) = L$ of order $|F|$.
4. **Hypercenter and system normalizers of $Q_{m,F}$ (`prop_quotient`, `prop_quotient_primePow`)**:
   We show $Z_\infty(B_{m,F} \times U) = \{1\} \times U$, classify the $|F|^m$ system normalizers
   $J \times U$ as $J$ ranges over the order-$2$ subgroups of $B_{m,F}$, and prove that the
   least number of system normalizers of $G_{m,F} / \Phi(G_{m,F})$ intersecting in the hypercenter
   is $2$.

## Main declarations

- `invXAut`, `invXHom`, `BGroup`, `bInvElem`, `conj_τ`, `instNormalLSub`, `card_LSub`, `bHom`,
  `uHom`, `qHom`, `ker_qHom`, `surjective_qHom`, `quotientLSubMulEquiv`
- `commutator_uElem_τ`, `lem_commutator`, `lem_commutator_primePow`
- `frattini_BGroup_prod_UAut`, `prop_frattini`, `prop_frattini_primePow`
- `center_BGroup_eq_bot`, `prop_quotient`, `prop_quotient_primePow`

## Source correspondence

- `On_Intersections_of_System_Normalizers_2_.tex`:
  - Section 3.2, `\label{lem:commutator}` and `\label{eq:commutator}` (lines 206–230):
    `commutator_uElem_τ`, `lem_commutator`, `lem_commutator_primePow`.
  - Section 3.2, `\label{eq:quotient}`–`\label{prop:frattini}` (lines 232–268):
    `BGroup`, `quotientLSubMulEquiv`, `frattini_BGroup_prod_UAut`, `prop_frattini`,
    `prop_frattini_primePow`.
  - Section 3.2, `\label{prop:quotient}` (lines 271–301):
    `center_BGroup_eq_bot`, `prop_quotient`, `prop_quotient_primePow`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise commutatorElement
open PaperLib

namespace Papers.arxiv_2609_22764

/-! ### 1. The quotient group $B_{m,F}$ and $G_{m,F} / L \simeq^* B_{m,F} \times U$ -/

section QuotientStructure

private lemma zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  rcases (by omega : x.val = 0 ∨ x.val = 1) with h | h
  · exact Or.inl (ZMod.val_injective 2 (h.trans ZMod.val_zero.symm))
  · exact Or.inr (ZMod.val_injective 2 (h.trans (ZMod.val_one 2).symm))

/-- Scalar inversion $-I_{\mathsf{X}}$ on $\mathrm{Multiplicative}(\mathsf{X})$. -/
def invXAut (F : Type*) [Field F] (m : ℕ) : MulAut (Multiplicative (XSpace F m)) where
  toFun x := Multiplicative.ofAdd (-Multiplicative.toAdd x)
  invFun x := Multiplicative.ofAdd (-Multiplicative.toAdd x)
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x₁ x₂ := by
    apply Multiplicative.toAdd.injective
    simp [add_comm]

/-- Action of `invXAut F m` negates every vector in `XSpace F m`. -/
@[simp]
theorem invXAut_apply {F : Type*} [Field F] (m : ℕ) (x : XSpace F m) :
    Multiplicative.toAdd (invXAut F m (Multiplicative.ofAdd x)) = -x :=
  rfl

/-- The scalar inversion `invXAut F m` is an involution. -/
@[simp]
theorem invXAut_mul_invXAut {F : Type*} [Field F] (m : ℕ) :
    invXAut F m * invXAut F m = 1 := by
  ext x
  simp [invXAut]

/-- Action homomorphism $\mathbb{Z}/2\mathbb{Z} \to^* \mathrm{Aut}(\mathsf{X})$ for
`BGroup F m`. -/
def invXHom (F : Type*) [Field F] (m : ℕ) :
    Multiplicative (ZMod 2) →* MulAut (Multiplicative (XSpace F m)) :=
  zmodTwoPowHom (invXAut F m) (invXAut_mul_invXAut m)

/-- Semidirect product $\mathsf{X} \rtimes \langle -I_{\mathsf{X}} \rangle$ over a field $F$ and
dimension $m$. -/
abbrev BGroup (F : Type*) [Field F] (m : ℕ) : Type _ :=
  Multiplicative (XSpace F m) ⋊[invXHom F m] Multiplicative (ZMod 2)

/-- Element $(\mathbf{x}, -I_{\mathsf{X}})$ in `BGroup F m`. -/
def bInvElem (F : Type*) [Field F] (m : ℕ) (x : XSpace F m) : BGroup F m :=
  ⟨Multiplicative.ofAdd x, Multiplicative.ofAdd 1⟩

/-- Left semidirect-product component of `bInvElem F m x`. -/
@[simp]
theorem left_bInvElem {F : Type*} [Field F] (m : ℕ) (x : XSpace F m) :
    (bInvElem F m x).left = Multiplicative.ofAdd x :=
  rfl

/-- Right semidirect-product component of `bInvElem F m x`. -/
@[simp]
theorem right_bInvElem {F : Type*} [Field F] (m : ℕ) (x : XSpace F m) :
    (bInvElem F m x).right = Multiplicative.ofAdd 1 :=
  rfl

/-- Conjugating a translation `τ F m v` by `g : ShearAffineGroup F m` acts via `g.right`. -/
theorem conj_τ (F : Type*) [Field F] {m : ℕ} (g : ShearAffineGroup F m) (v : VSpace F m) :
    g * τ F m v * g⁻¹ = τ F m (Multiplicative.toAdd (g.right.1 (Multiplicative.ofAdd v))) := by
  refine SemidirectProduct.ext ?_ ?_
  · apply Multiplicative.toAdd.injective
    have hinv_left : g⁻¹.left = (g.right⁻¹).1 (g.left⁻¹) := SemidirectProduct.inv_left g
    have hcancel : g.right.1 (g⁻¹.left) = g.left⁻¹ := by
      rw [hinv_left]
      change (actionHom F m g.right * actionHom F m g.right⁻¹) g.left⁻¹ = g.left⁻¹
      rw [← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, left_τ, right_τ,
      mul_one, hcancel, actionHom_apply, toAdd_mul, toAdd_inv, toAdd_ofAdd]
    abel
  · simp

/-- The vertical translation subgroup `LSub F m` is normal in `ShearAffineGroup F m`. -/
instance instNormalLSub (F : Type*) [Field F] (m : ℕ) : (LSub F m).Normal where
  conj_mem x hx g := by
    obtain ⟨z, rfl⟩ := mem_LSub_iff.mp hx
    rw [conj_τ]
    have hmem : g.right.1 ∈ (hAutPairHom F m).range := (range_hAutPairHom F m).symm ▸ g.right.2
    obtain ⟨⟨b, s⟩, hs⟩ := hmem
    have hgr : g.right.1 = hAutPairHom F m (b, s) := hs.symm
    rcases zmod_two_cases (Multiplicative.toAdd s) with hs0 | hs1
    · refine mem_LSub_iff.mpr ⟨z, congrArg (τ F m) ?_⟩
      rw [hgr]
      simp [hs0]
    · refine mem_LSub_iff.mpr ⟨-z, congrArg (τ F m) ?_⟩
      rw [hgr]
      have h1 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
      simp only [hAutPairHom_apply, zmodTwoPowHom_apply, MulAut.mul_apply,
        hs1, h1, pow_one]
      change Multiplicative.toAdd
        (shearAut F m (Multiplicative.toAdd b) (Multiplicative.ofAdd (-((0 : XSpace F m), z)))) =
        (0, -z)
      simp

/-- The vertical translation subgroup `LSub F m` has cardinality `Nat.card F`. -/
theorem card_LSub (F : Type*) [Field F] (m : ℕ) :
    Nat.card (LSub F m) = Nat.card F := by
  have hinj : Function.Injective (zTransHom F m) := by
    intro a b h
    have h0 := Prod.mk.inj (τ_injective m h)
    exact Multiplicative.toAdd.injective h0.2
  let e : Multiplicative F ≃* LSub F m := MonoidHom.ofInjective hinj
  exact (Nat.card_congr e.symm.toEquiv).trans rfl

private lemma invXHom_apply_of_zero {F : Type*} [Field F] {m : ℕ}
    {s : Multiplicative (ZMod 2)} (hs : Multiplicative.toAdd s = 0)
    (x : Multiplicative (XSpace F m)) :
    invXHom F m s x = x := by
  simp [invXHom, hs]

private lemma invXHom_apply_of_one {F : Type*} [Field F] {m : ℕ}
    {s : Multiplicative (ZMod 2)} (hs : Multiplicative.toAdd s = 1)
    (x : Multiplicative (XSpace F m)) :
    invXHom F m s x = invXAut F m x := by
  have h1 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
  simp [invXHom, hs, h1]

private lemma hAut_fst_mul_of_pair {F : Type*} [Field F] {m : ℕ} (h2 : (2 : F) ≠ 0)
    {h : HAut F m} {b : Multiplicative (XSpace F m)} {s : Multiplicative (ZMod 2)}
    (hs : hAutMulEquiv F m h2 h = (b, s)) (v : Multiplicative (VSpace F m)) :
    (Multiplicative.toAdd (h.1 v)).1 =
      Multiplicative.toAdd (invXHom F m s (Multiplicative.ofAdd (Multiplicative.toAdd v).1)) := by
  have hpair : hAutPairHom F m (b, s) = h.1 := by
    have hsymm : (hAutMulEquiv F m h2).symm (b, s) = h :=
      (MulEquiv.symm_apply_eq (hAutMulEquiv F m h2)).mpr hs.symm
    exact congrArg Subtype.val hsymm
  rw [← hpair]
  rcases zmod_two_cases (Multiplicative.toAdd s) with hs0 | hs1
  · rw [invXHom_apply_of_zero hs0]
    simp only [hAutPairHom_apply, zmodTwoPowHom_apply, MulAut.mul_apply,
      hs0, ZMod.val_zero, pow_zero, MulAut.one_apply, shearHom_apply]
    change (Multiplicative.toAdd
      (shearAut F m (Multiplicative.toAdd b) (Multiplicative.ofAdd (Multiplicative.toAdd v)))).1 =
      (Multiplicative.toAdd v).1
    rw [shearAut_apply]
  · rw [invXHom_apply_of_one hs1]
    have h1 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
    simp only [hAutPairHom_apply, zmodTwoPowHom_apply, MulAut.mul_apply,
      hs1, h1, pow_one, shearHom_apply]
    change (Multiplicative.toAdd
      (shearAut F m (Multiplicative.toAdd b) (Multiplicative.ofAdd (-Multiplicative.toAdd v)))).1 =
      - (Multiplicative.toAdd v).1
    rw [shearAut_apply]
    rfl

/-- Canonical quotient homomorphism `ShearAffineGroup F m →* BGroup F m` when `(2 : F) ≠ 0`. -/
noncomputable def bHom (F : Type*) [Field F] (m : ℕ) (h2 : (2 : F) ≠ 0) :
    ShearAffineGroup F m →* BGroup F m where
  toFun g :=
    ⟨Multiplicative.ofAdd (Multiplicative.toAdd g.left).1, (hAutMulEquiv F m h2 g.right).2⟩
  map_one' := by
    ext <;> simp
  map_mul' g₁ g₂ := by
    rcases hp₁ : hAutMulEquiv F m h2 g₁.right with ⟨b₁, s₁⟩
    rcases hp₂ : hAutMulEquiv F m h2 g₂.right with ⟨b₂, s₂⟩
    refine SemidirectProduct.ext ?_ ?_
    · apply Multiplicative.toAdd.injective
      simp only [SemidirectProduct.mul_left, actionHom_apply, toAdd_mul,
        toAdd_ofAdd, Prod.fst_add]
      rw [hAut_fst_mul_of_pair h2 hp₁ g₂.left]
    · simp [map_mul, hp₁, hp₂]

/-- Canonical projection `ShearAffineGroup F m →* UAut F m` when `(2 : F) ≠ 0`. -/
noncomputable def uHom (F : Type*) [Field F] (m : ℕ) (h2 : (2 : F) ≠ 0) :
    ShearAffineGroup F m →* UAut F m :=
  (uAutMulEquiv F m).symm.toMonoidHom.comp
    ((MonoidHom.fst _ _).comp
      ((hAutMulEquiv F m h2).toMonoidHom.comp (SemidirectProduct.rightHom (φ := actionHom F m))))

/-- Surjective quotient homomorphism `ShearAffineGroup F m →* BGroup F m × UAut F m` with kernel
`LSub F m` when `(2 : F) ≠ 0`. -/
noncomputable def qHom (F : Type*) [Field F] (m : ℕ) (h2 : (2 : F) ≠ 0) :
    ShearAffineGroup F m →* BGroup F m × UAut F m :=
  (bHom F m h2).prod (uHom F m h2)

/-- When `(2 : F) ≠ 0`, the kernel of `qHom F m h2` equals `LSub F m`. -/
theorem ker_qHom (F : Type*) [Field F] (m : ℕ) (h2 : (2 : F) ≠ 0) :
    (qHom F m h2).ker = LSub F m := by
  ext g
  rw [MonoidHom.mem_ker, mem_LSub_iff]
  rcases hp : hAutMulEquiv F m h2 g.right with ⟨b, s⟩
  constructor
  · intro hq
    have hb1 : bHom F m h2 g = 1 := congrArg Prod.fst hq
    have hu1 : uHom F m h2 g = 1 := congrArg Prod.snd hq
    have hx0 : (Multiplicative.toAdd g.left).1 = 0 := by
      have := congrArg (fun x : BGroup F m ↦ Multiplicative.toAdd x.left) hb1
      simpa [bHom] using this
    have hs1 : s = 1 := by
      have := congrArg SemidirectProduct.right hb1
      simpa [bHom, hp] using this
    have hb_one : b = 1 := by
      have hu1' : (uAutMulEquiv F m).symm b = 1 := by
        simpa [uHom, hp] using hu1
      exact (uAutMulEquiv F m).symm.injective (hu1'.trans (map_one _).symm)
    have hright1 : g.right = 1 := by
      apply (hAutMulEquiv F m h2).injective
      rw [hp, map_one, hb_one, hs1]
      rfl
    refine ⟨(Multiplicative.toAdd g.left).2, SemidirectProduct.ext ?_ hright1⟩
    apply Multiplicative.toAdd.injective
    ext j
    · exact congrArg (fun x : XSpace F m ↦ x j) hx0
    · rfl
  · rintro ⟨z, rfl⟩
    have hright : (hAutMulEquiv F m h2) (τ F m (0, z)).right = (1, 1) := by
      rw [right_τ, map_one]
      rfl
    ext <;> simp [qHom, bHom, uHom]

/-- When `(2 : F) ≠ 0`, `qHom F m h2` is surjective. -/
theorem surjective_qHom (F : Type*) [Field F] (m : ℕ) (h2 : (2 : F) ≠ 0) :
    Function.Surjective (qHom F m h2) := by
  rintro ⟨⟨x, s⟩, u⟩
  let b := uAutMulEquiv F m u
  let h := (hAutMulEquiv F m h2).symm (b, s)
  let g : ShearAffineGroup F m := ⟨Multiplicative.ofAdd (Multiplicative.toAdd x, 0), h⟩
  have hright : hAutMulEquiv F m h2 g.right = (b, s) :=
    (hAutMulEquiv F m h2).apply_symm_apply (b, s)
  refine ⟨g, Prod.ext ?_ ?_⟩
  · refine SemidirectProduct.ext ?_ ?_
    · simp [qHom, bHom, g]
    · simp [qHom, bHom, hright]
  · simp [qHom, uHom, hright, b]

/-- Canonical isomorphism `(ShearAffineGroup F m ⧸ LSub F m) ≃* BGroup F m × UAut F m` when
`(2 : F) ≠ 0`. -/
noncomputable def quotientLSubMulEquiv (F : Type*) [Field F] (m : ℕ) (h2 : (2 : F) ≠ 0) :
    (ShearAffineGroup F m ⧸ LSub F m) ≃* BGroup F m × UAut F m :=
  (QuotientGroup.quotientMulEquivOfEq (ker_qHom F m h2).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (qHom F m h2) (surjective_qHom F m h2))

end QuotientStructure

/-! ### 2. Commutator identity and Frattini containment -/

section CommutatorLemma

/-- Commutator identity $\lbrack u_{\mathbf{b}}, \tau_{(\mathbf{x}, z)} \rbrack =
\tau_{(\mathbf{0}, \mathbf{b} \cdot \mathbf{x})}$. -/
theorem commutator_uElem_τ (F : Type*) [Field F] {m : ℕ} (b x : XSpace F m) (z : F) :
    ⁅uElem F m b, τ F m (x, z)⁆ = τ F m (0, b ⬝ᵥ x) := by
  rw [commutatorElement_def, mul_assoc (uElem F m b)]
  have hconj : uElem F m b * (τ F m (x, z) * (uElem F m b)⁻¹) =
      τ F m (x, z + b ⬝ᵥ x) := by
    rw [← mul_assoc, conj_τ]
    rfl
  rw [hconj, inv_τ, ← τ_add]
  congr 1
  ext j
  · change x j + -x j = 0
    abel
  · change z + b ⬝ᵥ x + -z = b ⬝ᵥ x
    abel

private lemma commute_of_mem_PSub_of_mem_LSub {F : Type*} [Field F] {m : ℕ}
    {g l : ShearAffineGroup F m} (hg : g ∈ PSub F m) (hl : l ∈ LSub F m) :
    Commute g l := by
  obtain ⟨z, rfl⟩ := mem_LSub_iff.mp hl
  obtain ⟨b, hb⟩ := mem_UAut_iff.mp hg
  change shearAut F m b = g.right.1 at hb
  rw [Commute, SemiconjBy]
  have hconj : g * τ F m (0, z) * g⁻¹ = τ F m (0, z) := by
    rw [conj_τ, ← hb]
    congr 1
    simp
  exact eq_mul_of_mul_inv_eq hconj

private lemma LSub_le_PSub (F : Type*) [Field F] (m : ℕ) :
    LSub F m ≤ PSub F m := by
  rintro g hg
  obtain ⟨z, rfl⟩ := mem_LSub_iff.mp hg
  change (1 : MulAut (Multiplicative (VSpace F m))) ∈ UAut F m
  exact OneMemClass.one_mem (UAut F m)

/-- For any field $F$ with $2 \ne 0$ and any $m \ge 1$, the subgroup `PSub F m` satisfies
`⁅PSub F m, PSub F m⁆ = LSub F m` and `LSub F m ≤ frattini (ShearAffineGroup F m)`. -/
theorem lem_commutator (F : Type*) [Field F] {m : ℕ} (hm : 1 ≤ m) (h2 : (2 : F) ≠ 0) :
    ⁅PSub F m, PSub F m⁆ = LSub F m ∧
    (_root_.commutator (PSub F m)).map (PSub F m).subtype = LSub F m ∧
    _root_.commutator (PSub F m) = (LSub F m).subgroupOf (PSub F m) ∧
    LSub F m ≤ frattini (ShearAffineGroup F m) := by
  have hcomm_eq : ⁅PSub F m, PSub F m⁆ = LSub F m := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.commutator_le]
      intro x hx y hy
      rw [← ker_qHom F m h2, MonoidHom.mem_ker, map_commutatorElement]
      obtain ⟨bx, hbx⟩ := mem_UAut_iff.mp hx
      obtain ⟨by_, hby⟩ := mem_UAut_iff.mp hy
      change shearAut F m bx = x.right.1 at hbx
      change shearAut F m by_ = y.right.1 at hby
      have hrx : (hAutMulEquiv F m h2) x.right = (Multiplicative.ofAdd bx, 1) := by
        apply (hAutMulEquiv F m h2).symm.injective
        rw [MulEquiv.symm_apply_apply]
        apply Subtype.ext
        change x.right.1 = hAutPairHom F m (Multiplicative.ofAdd bx, 1)
        simp [hbx]
      have hry : (hAutMulEquiv F m h2) y.right = (Multiplicative.ofAdd by_, 1) := by
        apply (hAutMulEquiv F m h2).symm.injective
        rw [MulEquiv.symm_apply_apply]
        apply Subtype.ext
        change y.right.1 = hAutPairHom F m (Multiplicative.ofAdd by_, 1)
        simp [hby]
      have hbx_right : (bHom F m h2 x).right = 1 := by
        simp [bHom, hrx]
      have hby_right : (bHom F m h2 y).right = 1 := by
        simp [bHom, hry]
      have hcommB : Commute (bHom F m h2 x) (bHom F m h2 y) := by
        refine SemidirectProduct.ext ?_ ?_
        · simp [hbx_right, hby_right, mul_comm]
        · simp [hbx_right, hby_right]
      have hcommU : Commute (uHom F m h2 x) (uHom F m h2 y) := by
        let eU := uAutMulEquiv F m
        apply eU.injective
        rw [map_mul, map_mul, mul_comm]
      exact Prod.ext hcommB.commutator_eq hcommU.commutator_eq
    · intro g hg
      obtain ⟨z, rfl⟩ := mem_LSub_iff.mp hg
      let j₀ : Fin m := ⟨0, hm⟩
      let b : XSpace F m := Pi.single j₀ z
      let v : VSpace F m := (Pi.single j₀ (1 : F), 0)
      have hb_mem : uElem F m b ∈ PSub F m := mem_UAut_iff.mpr ⟨b, rfl⟩
      have hv_mem : τ F m v ∈ PSub F m := by
        change (1 : MulAut (Multiplicative (VSpace F m))) ∈ UAut F m
        exact OneMemClass.one_mem (UAut F m)
      have hcomm_mem : ⁅uElem F m b, τ F m v⁆ ∈ ⁅PSub F m, PSub F m⁆ :=
        Subgroup.commutator_mem_commutator hb_mem hv_mem
      have hcomm_val : ⁅uElem F m b, τ F m v⁆ = τ F m (0, z) := by
        simpa [v, b] using commutator_uElem_τ F b (Pi.single j₀ (1 : F)) 0
      rwa [hcomm_val] at hcomm_mem
  have hmap_eq : (_root_.commutator (PSub F m)).map (PSub F m).subtype = LSub F m := by
    rw [Subgroup.map_subtype_commutator, hcomm_eq]
  have hsub_eq : _root_.commutator (PSub F m) = (LSub F m).subgroupOf (PSub F m) := by
    apply Subgroup.map_subtype_inj.mp
    rw [hmap_eq, Subgroup.map_subgroupOf_eq_of_le (LSub_le_PSub F m)]
  have hle_frat : LSub F m ≤ frattini (ShearAffineGroup F m) := by
    rw [frattini, Order.radical, le_iInf₂_iff]
    intro M hM
    by_contra hnotle
    have hlt : M < M ⊔ LSub F m :=
      lt_of_le_of_ne le_sup_left fun heq ↦ hnotle (le_trans le_sup_right heq.symm.le)
    have htop : M ⊔ LSub F m = ⊤ := hM.lt_iff.mp hlt
    let π := QuotientGroup.mk' (LSub F m)
    have hmap_M : M.map π = ⊤ := by
      have h1 : (M ⊔ LSub F m).map π = ⊤ := by
        rw [htop]
        exact Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective (LSub F m))
      rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, sup_bot_eq] at h1
      exact h1
    have hdecomp : ∀ p ∈ PSub F m, ∃ m₀ ∈ PSub F m ⊓ M, ∃ l ∈ LSub F m, p = m₀ * l := by
      intro p hp
      have hp_map : π p ∈ M.map π := hmap_M ▸ Subgroup.mem_top _
      obtain ⟨m₀, hm₀M, hm₀_eq⟩ := Subgroup.mem_map.mp hp_map
      let l := m₀⁻¹ * p
      have hl_ker : l ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hm₀_eq, inv_mul_cancel]
      have hl_L : l ∈ LSub F m := by rwa [QuotientGroup.ker_mk'] at hl_ker
      have hm₀_P : m₀ ∈ PSub F m := by
        have h1 : p * l⁻¹ = m₀ := by simp [l]
        rw [← h1]
        exact (PSub F m).mul_mem hp ((PSub F m).inv_mem (LSub_le_PSub F m hl_L))
      exact ⟨m₀, ⟨hm₀_P, hm₀M⟩, l, hl_L, by simp [l]⟩
    have hcomm_le_M : ⁅PSub F m, PSub F m⁆ ≤ M := by
      rw [Subgroup.commutator_le]
      intro p₁ hp₁ p₂ hp₂
      obtain ⟨m₁, ⟨hm₁P, hm₁M⟩, l₁, hl₁L, rfl⟩ := hdecomp p₁ hp₁
      obtain ⟨m₂, ⟨hm₂P, hm₂M⟩, l₂, hl₂L, rfl⟩ := hdecomp p₂ hp₂
      have hc₁₂ : l₁ * m₂ = m₂ * l₁ := (commute_of_mem_PSub_of_mem_LSub hm₂P hl₁L).symm.eq
      have hc₂₁ : l₂⁻¹ * m₁⁻¹ = m₁⁻¹ * l₂⁻¹ :=
        (commute_of_mem_PSub_of_mem_LSub ((PSub F m).inv_mem hm₁P)
          ((LSub F m).inv_mem hl₂L)).symm.eq
      have hcl12 : l₁ * l₂ = l₂ * l₁ :=
        (commute_of_mem_PSub_of_mem_LSub (LSub_le_PSub F m hl₁L) hl₂L).eq
      have h12 : (m₁ * l₁) * (m₂ * l₂) = (m₁ * m₂) * (l₁ * l₂) := by
        calc (m₁ * l₁) * (m₂ * l₂) = m₁ * (l₁ * m₂) * l₂ := by group
          _ = m₁ * (m₂ * l₁) * l₂ := by rw [hc₁₂]
          _ = (m₁ * m₂) * (l₁ * l₂) := by group
      have hinv12 : (m₁ * l₁)⁻¹ * (m₂ * l₂)⁻¹ = (l₁ * l₂)⁻¹ * (m₁⁻¹ * m₂⁻¹) := by
        calc (m₁ * l₁)⁻¹ * (m₂ * l₂)⁻¹ = l₁⁻¹ * (m₁⁻¹ * l₂⁻¹) * m₂⁻¹ := by group
          _ = l₁⁻¹ * (l₂⁻¹ * m₁⁻¹) * m₂⁻¹ := by rw [hc₂₁]
          _ = (l₂ * l₁)⁻¹ * (m₁⁻¹ * m₂⁻¹) := by group
          _ = (l₁ * l₂)⁻¹ * (m₁⁻¹ * m₂⁻¹) := by rw [hcl12]
      have hcomm_eq_m : ⁅m₁ * l₁, m₂ * l₂⁆ = ⁅m₁, m₂⁆ := by
        rw [commutatorElement_def, mul_assoc (m₁ * l₁ * (m₂ * l₂)), h12, hinv12]
        calc (m₁ * m₂) * (l₁ * l₂) * ((l₁ * l₂)⁻¹ * (m₁⁻¹ * m₂⁻¹))
            = (m₁ * m₂) * ((l₁ * l₂) * (l₁ * l₂)⁻¹) * (m₁⁻¹ * m₂⁻¹) := by group
          _ = (m₁ * m₂) * (m₁⁻¹ * m₂⁻¹) := by rw [mul_inv_cancel, mul_one]
          _ = ⁅m₁, m₂⁆ := by rw [commutatorElement_def]; group
      rw [hcomm_eq_m, commutatorElement_def]
      exact M.mul_mem (M.mul_mem (M.mul_mem hm₁M hm₂M) (M.inv_mem hm₁M)) (M.inv_mem hm₂M)
    exact hnotle (hcomm_eq ▸ hcomm_le_M)
  exact ⟨hcomm_eq, hmap_eq, hsub_eq, hle_frat⟩

/-- For every odd prime power `q` and integer `m ≥ 1`, the subgroup `PSub` of `PaperGroup q m hq`
satisfies `⁅PSub, PSub⁆ = LSub` and `LSub ≤ frattini (PaperGroup q m hq)`. -/
theorem lem_commutator_primePow {q m : ℕ} (hq : IsPrimePow q) (hodd : Odd q) (hm : 1 ≤ m) :
    ⁅PSub (PrimePowField q hq) m, PSub (PrimePowField q hq) m⁆ =
      LSub (PrimePowField q hq) m ∧
    LSub (PrimePowField q hq) m ≤ frattini (PaperGroup q m hq) := by
  have h := lem_commutator (PrimePowField q hq) hm (two_ne_zero_primePowField hq hodd)
  exact ⟨h.1, h.2.2.2⟩

end CommutatorLemma

/-! ### 3. Frattini subgroup of `ShearAffineGroup F m` and its quotient -/

section FrattiniProposition

private lemma invXHom_toAdd_left_mul {F : Type*} [Field F] {m : ℕ}
    (s : Multiplicative (ZMod 2)) (x : Multiplicative (XSpace F m)) :
    Multiplicative.toAdd (invXHom F m s x) =
      Multiplicative.toAdd x ∨
    Multiplicative.toAdd (invXHom F m s x) = -Multiplicative.toAdd x := by
  rcases zmod_two_cases (Multiplicative.toAdd s) with hs0 | hs1
  · rw [invXHom_apply_of_zero hs0]
    exact Or.inl rfl
  · rw [invXHom_apply_of_one hs1]
    exact Or.inr rfl

private lemma invXHom_toAdd_left_inv {F : Type*} [Field F] {m : ℕ}
    (q₁ q₂ : BGroup F m) :
    Multiplicative.toAdd ((q₁⁻¹ * q₂).left) =
      Multiplicative.toAdd q₂.left - Multiplicative.toAdd q₁.left ∨
    Multiplicative.toAdd ((q₁⁻¹ * q₂).left) =
      -(Multiplicative.toAdd q₂.left - Multiplicative.toAdd q₁.left) := by
  have hleft : (q₁⁻¹ * q₂).left = invXHom F m q₁.right⁻¹ (q₁.left⁻¹ * q₂.left) := by
    have hinv : q₁⁻¹.left = invXHom F m q₁.right⁻¹ q₁.left⁻¹ := SemidirectProduct.inv_left q₁
    rw [SemidirectProduct.mul_left, hinv, SemidirectProduct.inv_right, ← map_mul]
  rw [hleft]
  rcases invXHom_toAdd_left_mul q₁.right⁻¹ (q₁.left⁻¹ * q₂.left) with h | h
  · left
    rw [h, toAdd_mul, toAdd_inv, neg_add_eq_sub]
  · right
    rw [h, toAdd_mul, toAdd_inv, neg_add_eq_sub]

/-- For any finite field `F` and `m : ℕ`, the Frattini subgroup of `BGroup F m × UAut F m` is
trivial. -/
theorem frattini_BGroup_prod_UAut (F : Type*) [Field F] [Finite F] (m : ℕ) :
    frattini (BGroup F m × UAut F m) = ⊥ := by
  classical
  let _ := Fintype.ofFinite F
  let p := ringChar F
  obtain ⟨f, hp, _⟩ := FiniteField.card F p
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : CharP F p := ringChar.charP F
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let ι := Module.Free.ChooseBasisIndex (ZMod p) (XSpace F m)
  let B : Module.Basis ι (ZMod p) (XSpace F m) := Module.Free.chooseBasis (ZMod p) (XSpace F m)
  let σ : BGroup F m × UAut F m →* Multiplicative (ZMod 2) :=
    (SemidirectProduct.rightHom (φ := invXHom F m)).comp (MonoidHom.fst _ _)
  have hσ_surj : Function.Surjective σ := fun s ↦ ⟨(⟨1, s⟩, 1), rfl⟩
  have hσ_idx : σ.ker.index = 2 := by
    rw [Subgroup.index_eq_card]
    have e : ((BGroup F m × UAut F m) ⧸ σ.ker) ≃* Multiplicative (ZMod 2) :=
      QuotientGroup.quotientKerEquivOfSurjective σ hσ_surj
    exact (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 2)
  have hσ_max : IsCoatom σ.ker :=
    Subgroup.isCoatom_of_index_prime (by rw [hσ_idx]; exact Nat.prime_two)
  let K : ι → Subgroup (BGroup F m) := fun i ↦
    { carrier := { q : BGroup F m | B.repr (Multiplicative.toAdd q.left) i = 0 }
      one_mem' := by simp
      mul_mem' := by
        intro q₁ q₂ h₁ h₂
        change B.repr (Multiplicative.toAdd (q₁ * q₂).left) i = 0
        rw [SemidirectProduct.mul_left, toAdd_mul, map_add, Finsupp.add_apply, h₁, zero_add]
        rcases invXHom_toAdd_left_mul q₁.right q₂.left with h | h
        · rw [h, h₂]
        · rw [h, map_neg, Finsupp.neg_apply, h₂, neg_zero]
      inv_mem' := by
        intro q hq
        change B.repr (Multiplicative.toAdd q⁻¹.left) i = 0
        rw [SemidirectProduct.inv_left]
        rcases invXHom_toAdd_left_mul q.right⁻¹ q.left⁻¹ with h | h
        · rw [h, toAdd_inv, map_neg, Finsupp.neg_apply, hq, neg_zero]
        · rw [h, toAdd_inv, neg_neg, hq] }
  have hK_idx : ∀ i : ι, (K i).index = p := by
    intro i
    rw [Subgroup.index_eq_card]
    let φ : BGroup F m ⧸ K i → ZMod p := Quotient.lift
      (fun q : BGroup F m ↦ B.repr (Multiplicative.toAdd q.left) i)
      (fun q₁ q₂ hrel ↦ by
        have hmem : q₁⁻¹ * q₂ ∈ K i := (QuotientGroup.leftRel_apply).mp hrel
        change B.repr (Multiplicative.toAdd (q₁⁻¹ * q₂).left) i = 0 at hmem
        rcases invXHom_toAdd_left_inv q₁ q₂ with h | h
        · rw [h, map_sub, Finsupp.sub_apply, sub_eq_zero] at hmem
          exact hmem.symm
        · rw [h, map_neg, map_sub, Finsupp.neg_apply, Finsupp.sub_apply, neg_eq_zero,
            sub_eq_zero] at hmem
          exact hmem.symm)
    have hφ_bij : Function.Bijective φ := by
      refine ⟨fun u₁ u₂ h ↦ ?_, fun c ↦ ?_⟩
      · induction u₁ using Quotient.inductionOn with | h q₁ =>
        induction u₂ using Quotient.inductionOn with | h q₂ =>
        apply Quotient.sound
        change (QuotientGroup.leftRel (K i)) q₁ q₂
        rw [QuotientGroup.leftRel_apply]
        change B.repr (Multiplicative.toAdd (q₁⁻¹ * q₂).left) i = 0
        have hdiff : B.repr (Multiplicative.toAdd q₂.left) i -
            B.repr (Multiplicative.toAdd q₁.left) i = 0 := sub_eq_zero.mpr h.symm
        rcases invXHom_toAdd_left_inv q₁ q₂ with h1 | h1
        · rw [h1, map_sub, Finsupp.sub_apply]
          exact hdiff
        · rw [h1, map_neg, map_sub, Finsupp.neg_apply, Finsupp.sub_apply, hdiff, neg_zero]
      · refine ⟨Quotient.mk _ ⟨Multiplicative.ofAdd (c • B i), 1⟩, ?_⟩
        simp [φ]
    exact (Nat.card_congr (Equiv.ofBijective φ hφ_bij)).trans (Nat.card_zmod p)
  let M : ι → Subgroup (BGroup F m × UAut F m) := fun i ↦ (K i).prod ⊤
  have hM_max : ∀ i : ι, IsCoatom (M i) := by
    intro i
    apply Subgroup.isCoatom_of_index_prime
    simpa [M, Subgroup.index_prod, hK_idx i] using hp
  let ψ : ι → (BGroup F m × UAut F m →* Multiplicative (ZMod p)) := fun i ↦
    { toFun := fun x ↦ Multiplicative.ofAdd (B.repr (Multiplicative.toAdd (uAutMulEquiv F m x.2)) i)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [Prod.snd_mul, map_mul, toAdd_mul, map_add, Finsupp.add_apply, ofAdd_add] }
  have hψ_surj : ∀ i : ι, Function.Surjective (ψ i) := by
    intro i y
    let c := Multiplicative.toAdd y
    refine ⟨(1, (uAutMulEquiv F m).symm (Multiplicative.ofAdd (c • B i))), ?_⟩
    simp [ψ, c]
  have hN_max : ∀ i : ι, IsCoatom (ψ i).ker := by
    intro i
    apply Subgroup.isCoatom_of_index_prime
    have hidx : (ψ i).ker.index = p := by
      rw [Subgroup.index_eq_card]
      have e := QuotientGroup.quotientKerEquivOfSurjective (ψ i) (hψ_surj i)
      exact (Nat.card_congr e.toEquiv).trans (Nat.card_zmod p)
    rw [hidx]
    exact hp
  rw [eq_bot_iff]
  rintro ⟨q, u⟩ hmem
  have hright : q.right = 1 := by
    have h1 : (q, u) ∈ σ.ker := frattini_le_coatom hσ_max hmem
    simpa [σ] using h1
  have hleft : q.left = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_one]
    apply B.repr.injective
    ext i
    have hi : (q, u) ∈ M i := frattini_le_coatom (hM_max i) hmem
    have hqi : q ∈ K i := hi.1
    change B.repr (Multiplicative.toAdd q.left) i = 0 at hqi
    simpa using hqi
  have hu : u = 1 := by
    apply (uAutMulEquiv F m).injective
    rw [map_one]
    apply Multiplicative.toAdd.injective
    rw [toAdd_one]
    apply B.repr.injective
    ext i
    have hi : (q, u) ∈ (ψ i).ker := frattini_le_coatom (hN_max i) hmem
    rw [MonoidHom.mem_ker] at hi
    have hi' : B.repr (Multiplicative.toAdd (uAutMulEquiv F m u)) i = 0 :=
      Multiplicative.ofAdd.injective hi
    simpa using hi'
  exact Prod.ext (SemidirectProduct.ext hleft hright) hu

/-- For every finite field $F$ with $2 \ne 0$ and every $m \ge 1$, `ShearAffineGroup F m` satisfies
`frattini (ShearAffineGroup F m) = LSub F m` of order `Nat.card F`, and
`frattini (ShearAffineGroup F m ⧸ LSub F m) = ⊥`. -/
theorem prop_frattini (F : Type*) [Field F] [Finite F] {m : ℕ}
    (hm : 1 ≤ m) (h2 : (2 : F) ≠ 0) :
    frattini (ShearAffineGroup F m) = LSub F m ∧
    Nat.card (frattini (ShearAffineGroup F m)) = Nat.card F ∧
    frattini (ShearAffineGroup F m ⧸ LSub F m) = ⊥ := by
  have hQ_frat : frattini (ShearAffineGroup F m ⧸ LSub F m) = ⊥ := by
    let e := quotientLSubMulEquiv F m h2
    have hle := frattini_le_comap_frattini_of_surjective (φ := e.toMonoidHom) e.surjective
    rw [frattini_BGroup_prod_UAut, MonoidHom.comap_bot,
      e.toMonoidHom.ker_eq_bot_iff.mpr e.injective] at hle
    exact le_bot_iff.mp hle
  have hle_L : frattini (ShearAffineGroup F m) ≤ LSub F m := by
    have hle := frattini_le_comap_frattini_of_surjective (surjective_qHom F m h2)
    rwa [frattini_BGroup_prod_UAut, MonoidHom.comap_bot, ker_qHom] at hle
  have hL_le : LSub F m ≤ frattini (ShearAffineGroup F m) := (lem_commutator F hm h2).2.2.2
  have heq : frattini (ShearAffineGroup F m) = LSub F m := le_antisymm hle_L hL_le
  have hcard : Nat.card (frattini (ShearAffineGroup F m)) = Nat.card F := by
    rw [heq, card_LSub]
  exact ⟨heq, hcard, hQ_frat⟩

/-- For every odd prime power `q` and integer `m ≥ 1`, `frattini (PaperGroup q m hq)` equals
`LSub (PrimePowField q hq) m` of cardinality `q`, and the quotient modulo `LSub` has trivial
Frattini subgroup. -/
theorem prop_frattini_primePow {q m : ℕ} (hq : IsPrimePow q) (hodd : Odd q) (hm : 1 ≤ m) :
    frattini (PaperGroup q m hq) = LSub (PrimePowField q hq) m ∧
    Nat.card (frattini (PaperGroup q m hq)) = q ∧
    frattini (PaperGroup q m hq ⧸ LSub (PrimePowField q hq) m) = ⊥ := by
  have h := prop_frattini (PrimePowField q hq) hm (two_ne_zero_primePowField hq hodd)
  rw [card_primePowField hq] at h
  exact h

end FrattiniProposition

/-! ### 4. Hypercenter and system normalizers of the Frattini quotient -/

section QuotientProposition

private lemma bInvElem_ne_one {F : Type*} [Field F] {m : ℕ} (x : XSpace F m) :
    bInvElem F m x ≠ 1 := by
  intro h
  have hr := congrArg (fun q : BGroup F m ↦ Multiplicative.toAdd q.right) h
  simp [bInvElem] at hr

private lemma bInvElem_mul_self {F : Type*} [Field F] {m : ℕ} (x : XSpace F m) :
    bInvElem F m x * bInvElem F m x = 1 := by
  have h11 : ((1 : ZMod 2) + 1).val = 0 := by decide
  refine SemidirectProduct.ext ?_ ?_
  · apply Multiplicative.toAdd.injective
    rw [SemidirectProduct.mul_left, left_bInvElem, right_bInvElem,
      invXHom_apply_of_one (rfl : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 1),
      toAdd_mul, invXAut_apply, toAdd_ofAdd, SemidirectProduct.one_left, toAdd_one, add_neg_cancel]
  · apply Multiplicative.toAdd.injective
    simp only [SemidirectProduct.mul_right, right_bInvElem, toAdd_mul, toAdd_ofAdd]
    exact ZMod.val_injective 2 (h11.trans ZMod.val_zero.symm)

private lemma bInvElem_injective {F : Type*} [Field F] (m : ℕ) :
    Function.Injective (bInvElem F m) := by
  intro x₁ x₂ h
  have hl := congrArg (fun q : BGroup F m ↦ Multiplicative.toAdd q.left) h
  simpa [bInvElem] using hl

private lemma zpowers_eq_pair_of_involution {G : Type*} [Group G] {x : G} (hx : x * x = 1) :
    (Subgroup.zpowers x : Set G) = {1, x} := by
  ext y
  simp only [SetLike.mem_coe, Subgroup.mem_zpowers_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, rfl⟩
    have hx2 : x ^ (2 : ℤ) = 1 := by rw [← Int.ofNat_two, zpow_natCast, sq, hx]
    have hdiv : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
    have hpow : x ^ k = x ^ (k % 2) := by
      conv_lhs => rw [hdiv, zpow_add, zpow_mul, hx2, one_zpow, one_mul]
    rw [hpow]
    rcases Int.emod_two_eq_zero_or_one k with h0 | h1
    · exact Or.inl (by simp [h0])
    · exact Or.inr (by simp [h1])
  · rintro (hy | hy)
    · rw [hy]
      exact ⟨0, zpow_zero x⟩
    · rw [hy]
      exact ⟨1, zpow_one x⟩

private lemma card_zpowers_of_involution {G : Type*} [Group G] {x : G}
    (hx1 : x ≠ 1) (hx2 : x * x = 1) : Nat.card (Subgroup.zpowers x) = 2 := by
  classical
  have hset := zpowers_eq_pair_of_involution hx2
  have hmem : ∀ y : G, y ∈ Subgroup.zpowers x ↔ y = 1 ∨ y = x := fun y ↦ by
    have := Set.ext_iff.mp hset y
    simpa [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff] using this
  let e : Subgroup.zpowers x ≃ Bool :=
    { toFun := fun y ↦ if y.1 = 1 then false else true
      invFun := fun b ↦ match b with
        | false => 1
        | true => ⟨x, Subgroup.mem_zpowers x⟩
      left_inv := by
        rintro ⟨y, hy⟩
        rcases (hmem y).mp hy with rfl | rfl
        · exact Subtype.ext (by simp)
        · exact Subtype.ext (by simp [hx1])
      right_inv := by
        rintro (false | true)
        · simp
        · simp [hx1] }
  exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans Fintype.card_bool)

/-- When `(2 : F) ≠ 0` and `1 ≤ m`, `BGroup F m` has trivial center. -/
theorem center_BGroup_eq_bot (F : Type*) [Field F] {m : ℕ} (hm : 1 ≤ m) (h2 : (2 : F) ≠ 0) :
    Subgroup.center (BGroup F m) = ⊥ := by
  rw [eq_bot_iff]
  intro q hq
  rw [Subgroup.mem_center_iff] at hq
  have hs0 : Multiplicative.toAdd q.right = 0 := by
    rcases zmod_two_cases (Multiplicative.toAdd q.right) with hs0 | hs1
    · exact hs0
    · exfalso
      let j₀ : Fin m := ⟨0, hm⟩
      let x : XSpace F m := Pi.single j₀ (1 : F)
      have hcomm := congrArg (fun g : BGroup F m ↦ Multiplicative.toAdd g.left j₀)
        (hq (SemidirectProduct.inl (Multiplicative.ofAdd x)))
      simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply, invXHom_apply_of_one hs1,
        invXAut_apply, toAdd_mul, toAdd_ofAdd, Pi.add_apply, Pi.neg_apply] at hcomm
      have hx0 : x j₀ = 1 := Pi.single_eq_same (M := fun _ : Fin m ↦ F) j₀ 1
      have hadd : (1 : F) + Multiplicative.toAdd q.left j₀ =
          Multiplicative.toAdd q.left j₀ + -(1 : F) := by
        simpa [hx0] using hcomm
      rw [add_comm (Multiplicative.toAdd q.left j₀) (-(1 : F))] at hadd
      have hneg1 : (1 : F) = -(1 : F) := add_right_cancel hadd
      have h20 : (2 : F) = 0 := by
        rw [← one_add_one_eq_two]
        exact eq_neg_iff_add_eq_zero.mp hneg1
      exact h2 h20
  have hright1 : q.right = 1 := Multiplicative.toAdd.injective hs0
  have hcomm_inv := congrArg (fun g : BGroup F m ↦ Multiplicative.toAdd g.left)
    (hq (bInvElem F m 0))
  simp only [SemidirectProduct.mul_left, left_bInvElem, right_bInvElem, invXHom_apply_of_zero hs0,
    ofAdd_zero, mul_one, invXHom_apply_of_one (rfl : Multiplicative.toAdd
      (Multiplicative.ofAdd (1 : ZMod 2)) = 1), one_mul] at hcomm_inv
  change -Multiplicative.toAdd q.left = Multiplicative.toAdd q.left at hcomm_inv
  have hleft1 : q.left = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_one]
    ext j
    have hj := congrArg (fun x : XSpace F m ↦ x j) hcomm_inv
    have h2j : (2 : F) * Multiplicative.toAdd q.left j = 0 := by
      rw [← one_add_one_eq_two, add_mul, one_mul]
      exact eq_neg_iff_add_eq_zero.mp hj.symm
    exact (mul_eq_zero.mp h2j).resolve_left h2
  exact SemidirectProduct.ext hleft1 hright1

private lemma center_BGroup_prod_UAut (F : Type*) [Field F] {m : ℕ}
    (hm : 1 ≤ m) (h2 : (2 : F) ≠ 0) :
    Subgroup.center (BGroup F m × UAut F m) = (⊥ : Subgroup (BGroup F m)).prod ⊤ := by
  have hU_comm : IsMulCommutative (UAut F m) := by
    let e := uAutMulEquiv F m
    exact ⟨⟨fun a b ↦ e.injective ((map_mul e a b).trans ((mul_comm _ _).trans
      (map_mul e b a).symm))⟩⟩
  ext ⟨q, u⟩
  rw [Subgroup.mem_center_iff, Subgroup.mem_prod, Subgroup.mem_bot]
  simp only [Subgroup.mem_top, and_true]
  constructor
  · intro h
    have hqZ : q ∈ Subgroup.center (BGroup F m) := by
      rw [Subgroup.mem_center_iff]
      intro q'
      exact congrArg Prod.fst (h (q', 1))
    rwa [center_BGroup_eq_bot F hm h2, Subgroup.mem_bot] at hqZ
  · rintro rfl ⟨q', u'⟩
    exact Prod.ext (by simp) (hU_comm.1.comm u' u)

private lemma hypercenter_BGroup_prod_UAut (F : Type*) [Field F] {m : ℕ}
    (hm : 1 ≤ m) (h2 : (2 : F) ≠ 0) :
    Subgroup.hypercenter (BGroup F m × UAut F m) = (⊥ : Subgroup (BGroup F m)).prod ⊤ := by
  have hZ := center_BGroup_prod_UAut F hm h2
  refine (hypercenter_eq_center_of_center_quotient_eq_bot ?_).trans hZ
  let fstHom : BGroup F m × UAut F m →* BGroup F m := MonoidHom.fst _ _
  have hsurj : Function.Surjective fstHom := fun q ↦ ⟨(q, 1), rfl⟩
  have hker : fstHom.ker = Subgroup.center (BGroup F m × UAut F m) := by
    rw [hZ]
    ext ⟨q, u⟩
    simp [fstHom]
  let e : ((BGroup F m × UAut F m) ⧸ Subgroup.center (BGroup F m × UAut F m)) ≃* BGroup F m :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective fstHom hsurj)
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_center_iff] at hx
  have hex : e x ∈ Subgroup.center (BGroup F m) := by
    rw [Subgroup.mem_center_iff]
    intro y
    calc y * e x = e (e.symm y) * e x := by rw [e.apply_symm_apply]
      _ = e (e.symm y * x) := (map_mul e (e.symm y) x).symm
      _ = e (x * e.symm y) := by rw [hx (e.symm y)]
      _ = e x * e (e.symm y) := map_mul e x (e.symm y)
      _ = e x * y := by rw [e.apply_symm_apply]
  rw [center_BGroup_eq_bot F hm h2, Subgroup.mem_bot] at hex
  exact e.injective (hex.trans (map_one e).symm)

private lemma eq_bInvElem_of_sq_eq_one_BGroup {F : Type*} [Field F] {m : ℕ} (h2 : (2 : F) ≠ 0)
    {q : BGroup F m} (hq1 : q ≠ 1) (hq2 : q * q = 1) :
    ∃ x : XSpace F m, q = bInvElem F m x := by
  rcases zmod_two_cases (Multiplicative.toAdd q.right) with hs0 | hs1
  · exfalso
    have hright1 : q.right = 1 := Multiplicative.toAdd.injective hs0
    have hleft_sq := congrArg (fun g : BGroup F m ↦ Multiplicative.toAdd g.left) hq2
    simp only [SemidirectProduct.mul_left, invXHom_apply_of_zero hs0, toAdd_mul] at hleft_sq
    rw [SemidirectProduct.one_left, toAdd_one] at hleft_sq
    have hleft1 : q.left = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_one]
      ext j
      have hj := congrArg (fun x : XSpace F m ↦ x j) hleft_sq
      have h2j : (2 : F) * Multiplicative.toAdd q.left j = 0 := by
        rw [← one_add_one_eq_two, add_mul, one_mul]
        exact hj
      exact (mul_eq_zero.mp h2j).resolve_left h2
    exact hq1 (SemidirectProduct.ext hleft1 hright1)
  · refine ⟨Multiplicative.toAdd q.left, SemidirectProduct.ext ?_ ?_⟩
    · simp [bInvElem]
    · apply Multiplicative.toAdd.injective
      simp [bInvElem, hs1]

private lemma orderTwo_BGroup_iff {F : Type*} [Field F] {m : ℕ} (h2 : (2 : F) ≠ 0)
    (J : Subgroup (BGroup F m)) :
    Nat.card J = 2 ↔ ∃ x : XSpace F m, J = Subgroup.zpowers (bInvElem F m x) := by
  constructor
  · intro hJ
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have _ : IsCyclic J := isCyclic_of_prime_card hJ
    obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := J)
    have hu1 : (u : BGroup F m) ≠ 1 := by
      intro h
      have hu_eq : u = 1 := Subtype.ext h
      have hsub : Subsingleton J := ⟨fun a b ↦ by
        obtain ⟨ka, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hu a)
        obtain ⟨kb, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hu b)
        simp [hu_eq]⟩
      have hc : Nat.card J = 1 := Nat.card_unique
      omega
    have hfinJ : Finite J := Nat.finite_of_card_ne_zero (by omega)
    let _ := Fintype.ofFinite J
    have hcardJ : Fintype.card J = 2 := by rw [← Nat.card_eq_fintype_card, hJ]
    have hu2 : (u : BGroup F m) * (u : BGroup F m) = 1 := by
      have := congrArg Subtype.val (by simpa [hcardJ] using pow_card_eq_one (x := u))
      simpa [sq] using this
    obtain ⟨x, hx⟩ := eq_bInvElem_of_sq_eq_one_BGroup h2 hu1 hu2
    refine ⟨x, ?_⟩
    ext y
    rw [← hx, Subgroup.mem_zpowers_iff]
    constructor
    · intro hy
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hu ⟨y, hy⟩)
      exact ⟨k, congrArg Subtype.val hk⟩
    · rintro ⟨k, rfl⟩
      exact J.zpow_mem u.2 k
  · rintro ⟨x, rfl⟩
    exact card_zpowers_of_involution (bInvElem_ne_one x) (bInvElem_mul_self x)

private lemma orderTwo_BGroup_prod_UAut_iff {F : Type*} [Field F] {m : ℕ} (h2 : (2 : F) ≠ 0)
    (T : Subgroup (BGroup F m × UAut F m)) :
    Nat.card T = 2 ↔
      ∃ J : Subgroup (BGroup F m), Nat.card J = 2 ∧ T = J.prod ⊥ := by
  constructor
  · intro hT
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have _ : IsCyclic T := isCyclic_of_prime_card hT
    obtain ⟨w, hw⟩ := IsCyclic.exists_generator (α := T)
    have hw1 : (w : BGroup F m × UAut F m) ≠ 1 := by
      intro h
      have hw_eq : w = 1 := Subtype.ext h
      have hsub : Subsingleton T := ⟨fun a b ↦ by
        obtain ⟨ka, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hw a)
        obtain ⟨kb, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hw b)
        simp [hw_eq]⟩
      have hc : Nat.card T = 1 := Nat.card_unique
      omega
    have hfinT : Finite T := Nat.finite_of_card_ne_zero (by omega)
    let _ := Fintype.ofFinite T
    have hcardT : Fintype.card T = 2 := by rw [← Nat.card_eq_fintype_card, hT]
    have hw2 : (w : BGroup F m × UAut F m) * (w : BGroup F m × UAut F m) = 1 := by
      have := congrArg Subtype.val (by simpa [hcardT] using pow_card_eq_one (x := w))
      simpa [sq] using this
    have hu1 : w.1.2 = 1 := by
      have husq : w.1.2 * w.1.2 = 1 := congrArg Prod.snd hw2
      let e := uAutMulEquiv F m
      have hb2 := congrArg (fun u : UAut F m ↦ Multiplicative.toAdd (e u)) husq
      rw [map_mul, map_one, toAdd_mul, toAdd_one] at hb2
      apply e.injective
      rw [map_one]
      apply Multiplicative.toAdd.injective
      rw [toAdd_one]
      ext j
      have hj := congrArg (fun x : XSpace F m ↦ x j) hb2
      have h2j : (2 : F) * Multiplicative.toAdd (e w.1.2) j = 0 := by
        rw [← one_add_one_eq_two, add_mul, one_mul]
        exact hj
      exact (mul_eq_zero.mp h2j).resolve_left h2
    have hq1 : w.1.1 ≠ 1 := fun h ↦ hw1 (Prod.ext h hu1)
    have hq2 : w.1.1 * w.1.1 = 1 := congrArg Prod.fst hw2
    let J := Subgroup.zpowers w.1.1
    have hJ : Nat.card J = 2 := card_zpowers_of_involution hq1 hq2
    refine ⟨J, hJ, ?_⟩
    ext ⟨q, u⟩
    rw [Subgroup.mem_prod, Subgroup.mem_bot]
    constructor
    · intro hmem
      have hk : (⟨(q, u), hmem⟩ : T) ∈ Subgroup.zpowers w := hw ⟨(q, u), hmem⟩
      obtain ⟨k, hk'⟩ := Subgroup.mem_zpowers_iff.mp hk
      have hk_val : (w : BGroup F m × UAut F m) ^ k = (q, u) := congrArg Subtype.val hk'
      have hq_eq : q = w.1.1 ^ k := (congrArg Prod.fst hk_val).symm
      have hu_eq : u = w.1.2 ^ k := (congrArg Prod.snd hk_val).symm
      refine ⟨Subgroup.mem_zpowers_iff.mpr ⟨k, hq_eq.symm⟩, ?_⟩
      rw [hu_eq, hu1, one_zpow]
    · rintro ⟨⟨k, rfl⟩, rfl⟩
      have hpow : (w : BGroup F m × UAut F m) ^ k = (w.1.1 ^ k, 1) := by
        ext <;> simp [hu1]
      rw [← hpow]
      exact T.zpow_mem w.2 k
  · rintro ⟨J, hJ, rfl⟩
    let e : (J.prod (⊥ : Subgroup (UAut F m))) ≃ J :=
      { toFun := fun x ↦ ⟨x.1.1, x.2.1⟩
        invFun := fun y ↦ ⟨(y.1, 1), y.2, Subgroup.one_mem _⟩
        left_inv := by
          rintro ⟨⟨q, u⟩, hq, hu⟩
          change u ∈ (⊥ : Subgroup (UAut F m)) at hu
          rw [Subgroup.mem_bot] at hu
          subst hu
          rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact (Nat.card_congr e).trans hJ

private lemma normalizer_zpowers_bInvElem {F : Type*} [Field F] {m : ℕ} (h2 : (2 : F) ≠ 0)
    (x : XSpace F m) :
    Subgroup.normalizer ((Subgroup.zpowers (bInvElem F m x) : Subgroup (BGroup F m)) :
      Set (BGroup F m)) = Subgroup.zpowers (bInvElem F m x) := by
  have hx1 : bInvElem F m x ≠ 1 := bInvElem_ne_one x
  have hx2 : bInvElem F m x * bInvElem F m x = 1 := bInvElem_mul_self x
  have hset := zpowers_eq_pair_of_involution hx2
  have hmem_iff : ∀ y : BGroup F m,
      y ∈ Subgroup.zpowers (bInvElem F m x) ↔ y = 1 ∨ y = bInvElem F m x := fun y ↦ by
    have := Set.ext_iff.mp hset y
    simpa [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff] using this
  ext q
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro hq
    have hconj_mem : q * bInvElem F m x * q⁻¹ ∈ Subgroup.zpowers (bInvElem F m x) :=
      (hq (bInvElem F m x)).mp (Subgroup.mem_zpowers _)
    have hcomm : q * bInvElem F m x * q⁻¹ = bInvElem F m x := by
      rcases (hmem_iff _).mp hconj_mem with hbot | hself
      · exfalso
        exact hx1 (by
          calc bInvElem F m x = q⁻¹ * (q * bInvElem F m x * q⁻¹) * q := by group
            _ = q⁻¹ * 1 * q := by rw [hbot]
            _ = 1 := by group)
      · exact hself
    have hconj_val : q * bInvElem F m x = bInvElem F m x * q := eq_mul_of_mul_inv_eq hcomm
    rcases zmod_two_cases (Multiplicative.toAdd q.right) with hs0 | hs1
    · have hright1 : q.right = 1 := Multiplicative.toAdd.injective hs0
      have hl := congrArg (fun g : BGroup F m ↦ Multiplicative.toAdd g.left) hconj_val
      simp only [SemidirectProduct.mul_left, hright1, map_one, MulAut.one_apply, left_bInvElem,
        right_bInvElem, invXHom_apply_of_one (rfl : Multiplicative.toAdd
          (Multiplicative.ofAdd (1 : ZMod 2)) = 1), toAdd_mul, toAdd_ofAdd] at hl
      change Multiplicative.toAdd q.left + x = x + -Multiplicative.toAdd q.left at hl
      rw [add_comm x (-Multiplicative.toAdd q.left)] at hl
      have hneg : Multiplicative.toAdd q.left = -Multiplicative.toAdd q.left := add_right_cancel hl
      have hleft1 : q.left = 1 := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_one]
        ext j
        have hj := congrArg (fun v : XSpace F m ↦ v j) hneg
        have h2j : (2 : F) * Multiplicative.toAdd q.left j = 0 := by
          rw [← one_add_one_eq_two, add_mul, one_mul]
          exact eq_neg_iff_add_eq_zero.mp hj
        exact (mul_eq_zero.mp h2j).resolve_left h2
      have hq_eq : q = 1 := SemidirectProduct.ext hleft1 hright1
      rw [hq_eq]
      exact Subgroup.one_mem _
    · have hright1 : q.right = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective hs1
      have hl := congrArg (fun g : BGroup F m ↦ Multiplicative.toAdd g.left) hconj_val
      simp only [SemidirectProduct.mul_left, hright1, invXHom_apply_of_one (rfl :
        Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 1), left_bInvElem,
        toAdd_mul, toAdd_ofAdd] at hl
      change Multiplicative.toAdd q.left + -x = x + -Multiplicative.toAdd q.left at hl
      have hleft_x : q.left = Multiplicative.ofAdd x := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_ofAdd]
        ext j
        have hj := congrArg (fun v : XSpace F m ↦ v j) hl
        change Multiplicative.toAdd q.left j + -x j = x j + -Multiplicative.toAdd q.left j at hj
        have hadd : Multiplicative.toAdd q.left j + Multiplicative.toAdd q.left j = x j + x j := by
          calc Multiplicative.toAdd q.left j + Multiplicative.toAdd q.left j
              = (Multiplicative.toAdd q.left j + -x j) +
                  (x j + Multiplicative.toAdd q.left j) := by ring
            _ = (x j + -Multiplicative.toAdd q.left j) +
                  (x j + Multiplicative.toAdd q.left j) := by rw [hj]
            _ = x j + x j := by ring
        have h2j : (2 : F) * Multiplicative.toAdd q.left j = (2 : F) * x j := by
          simpa [two_mul] using hadd
        exact mul_left_cancel₀ h2 h2j
      have hq_eq : q = bInvElem F m x := SemidirectProduct.ext hleft_x hright1
      rw [hq_eq]
      exact Subgroup.mem_zpowers (bInvElem F m x)
  · intro hq
    exact Subgroup.le_normalizer hq

private lemma normalizer_prod_bot {A B : Type*} [Group A] [Group B] (J : Subgroup A) :
    Subgroup.normalizer (((J.prod (⊥ : Subgroup B)) : Subgroup (A × B)) : Set (A × B)) =
      (Subgroup.normalizer (J : Set A)).prod ⊤ := by
  ext ⟨a, b⟩
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_prod, Subgroup.mem_normalizer_iff]
  simp only [Subgroup.mem_top, and_true]
  constructor
  · intro h a'
    have ha' := h (a', 1)
    simpa [Subgroup.mem_prod, Subgroup.mem_bot] using ha'
  · rintro ha ⟨a', b'⟩
    simp only [Subgroup.mem_prod, Subgroup.mem_bot]
    have hconj1 : b * b' * b⁻¹ = 1 ↔ b' = 1 := by
      constructor
      · intro h1
        calc b' = b⁻¹ * (b * b' * b⁻¹) * b := by group
          _ = b⁻¹ * 1 * b := by rw [h1]
          _ = 1 := by group
      · rintro rfl
        simp
    exact and_congr (ha a') hconj1.symm

private lemma normalizer_prod_bot_of_card_two {F : Type*} [Field F] {m : ℕ} (h2 : (2 : F) ≠ 0)
    {J : Subgroup (BGroup F m)} (hJ : Nat.card J = 2) :
    Subgroup.normalizer (((J.prod (⊥ : Subgroup (UAut F m))) :
      Subgroup (BGroup F m × UAut F m)) : Set (BGroup F m × UAut F m)) = J.prod ⊤ := by
  obtain ⟨x, rfl⟩ := (orderTwo_BGroup_iff h2 J).mp hJ
  rw [normalizer_prod_bot, normalizer_zpowers_bInvElem h2 x]

private def bGroupEquivProd (F : Type*) [Field F] (m : ℕ) :
    BGroup F m ≃ Multiplicative (XSpace F m) × Multiplicative (ZMod 2) where
  toFun q := (q.left, q.right)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma card_BGroup_prod_UAut (F : Type*) [Field F] (m : ℕ) :
    Nat.card (BGroup F m × UAut F m) = 2 * (Nat.card F) ^ (2 * m) := by
  have hB : Nat.card (BGroup F m) = 2 * (Nat.card F) ^ m := by
    rw [Nat.card_congr (bGroupEquivProd F m), Nat.card_prod]
    change Nat.card (XSpace F m) * Nat.card (ZMod 2) = 2 * (Nat.card F) ^ m
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod 2, mul_comm]
  have hU : Nat.card (UAut F m) = (Nat.card F) ^ m := by
    rw [Nat.card_congr (uAutMulEquiv F m).toEquiv]
    change Nat.card (XSpace F m) = (Nat.card F) ^ m
    rw [Nat.card_fun, Nat.card_fin]
  rw [Nat.card_prod, hB, hU]
  ring

private lemma systemNormalizer_BGroup_prod_UAut_iff (F : Type*) [Field F] [Finite F] {m : ℕ}
    (hm : 1 ≤ m) (h2 : (2 : F) ≠ 0) (D : Subgroup (BGroup F m × UAut F m)) :
    D.IsSystemNormalizer ↔
      ∃ J : Subgroup (BGroup F m), Nat.card J = 2 ∧ D = J.prod ⊤ := by
  have _ : Finite (BGroup F m) := Finite.of_equiv _ (bGroupEquivProd F m).symm
  have _ : Finite (UAut F m) := Finite.of_equiv _ (uAutMulEquiv F m).symm.toEquiv
  let _ := Fintype.ofFinite F
  let p := ringChar F
  obtain ⟨f, hp, hFq⟩ := FiniteField.card F p
  have hFq_nat : Nat.card F = p ^ (f : ℕ) := (Nat.card_eq_fintype_card).trans hFq
  have hp2 : p ≠ 2 := by
    intro hp_eq
    have hchar2 : CharP F 2 := hp_eq ▸ inferInstance
    have h2zero : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
    exact h2 h2zero
  let r := (f : ℕ) * (2 * m)
  have hr : 1 ≤ r := Nat.mul_pos f.pos (Nat.mul_pos Nat.zero_lt_two hm)
  have hcardQ : Nat.card (BGroup F m × UAut F m) = 2 * p ^ r := by
    rw [card_BGroup_prod_UAut, hFq_nat, ← pow_mul]
  let π : BGroup F m × UAut F m →* Multiplicative (ZMod 2) :=
    (SemidirectProduct.rightHom (φ := invXHom F m)).comp (MonoidHom.fst _ _)
  let PQ : Subgroup (BGroup F m × UAut F m) := π.ker
  have _ : PQ.Normal := π.normal_ker
  let ePQ : PQ ≃ Multiplicative (XSpace F m) × UAut F m :=
    { toFun := fun x ↦ (x.1.1.left, x.1.2)
      invFun := fun y ↦ ⟨(⟨y.1, 1⟩, y.2), rfl⟩
      left_inv := by
        rintro ⟨⟨⟨q1, q2⟩, u⟩, hq⟩
        have hq1 : q2 = 1 := hq
        subst hq1
        rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcardPQ : Nat.card PQ = p ^ r := by
    have hU : Nat.card (UAut F m) = (Nat.card F) ^ m := by
      rw [Nat.card_congr (uAutMulEquiv F m).toEquiv]
      change Nat.card (XSpace F m) = (Nat.card F) ^ m
      rw [Nat.card_fun, Nat.card_fin]
    have hX : Nat.card (Multiplicative (XSpace F m)) = (Nat.card F) ^ m := by
      change Nat.card (XSpace F m) = (Nat.card F) ^ m
      rw [Nat.card_fun, Nat.card_fin]
    rw [Nat.card_congr ePQ, Nat.card_prod, hX, hU, ← pow_add, ← two_mul, hFq_nat, ← pow_mul]
  rw [systemNormalizer_iff_of_card_eq_two_mul_prime_pow hp hp2 hr hcardQ hcardPQ]
  constructor
  · rintro ⟨T, hTcard, rfl⟩
    obtain ⟨J, hJcard, rfl⟩ := (orderTwo_BGroup_prod_UAut_iff h2 T).mp hTcard
    exact ⟨J, hJcard, normalizer_prod_bot_of_card_two h2 hJcard⟩
  · rintro ⟨J, hJcard, rfl⟩
    refine ⟨J.prod ⊥, (orderTwo_BGroup_prod_UAut_iff h2 _).mpr ⟨J, hJcard, rfl⟩, ?_⟩
    exact (normalizer_prod_bot_of_card_two h2 hJcard).symm

/-- For any finite field $F$ with $2 \ne 0$ and any $m \ge 1$, the quotient
`ShearAffineGroup F m ⧸ LSub F m ≃* BGroup F m × UAut F m` satisfies:
1. $Z_\infty(B_{m,F} \times U) = \bot \times U$ and $|Z_\infty(G_{m,F} / L)| = |F|^m$;
2. The system normalizers of $B_{m,F} \times U$ are precisely $J \times U$ as $J$ ranges over the
   subgroups of order $2$ in $B_{m,F}$, and both $B_{m,F} \times U$ and $G_{m,F} / L$ have
   $|F|^m$ system normalizers;
3. The minimum system-normalizer intersection count is $2$ for $B_{m,F} \times U$,
   $G_{m,F} / L$, and $G_{m,F} / \Phi(G_{m,F})$. -/
theorem prop_quotient (F : Type*) [Field F] [Finite F] {m : ℕ}
    (hm : 1 ≤ m) (h2 : (2 : F) ≠ 0) :
    Subgroup.hypercenter (BGroup F m × UAut F m) = (⊥ : Subgroup (BGroup F m)).prod ⊤ ∧
    Nat.card (Subgroup.hypercenter (ShearAffineGroup F m ⧸ LSub F m)) = (Nat.card F) ^ m ∧
    (∀ D : Subgroup (BGroup F m × UAut F m),
      D.IsSystemNormalizer ↔
        ∃ J : Subgroup (BGroup F m), Nat.card J = 2 ∧ D = J.prod ⊤) ∧
    Nat.card { D : Subgroup (BGroup F m × UAut F m) // D.IsSystemNormalizer } =
      (Nat.card F) ^ m ∧
    Nat.card { D : Subgroup (ShearAffineGroup F m ⧸ LSub F m) // D.IsSystemNormalizer } =
      (Nat.card F) ^ m ∧
    Group.minSystemNormalizerInterCount (BGroup F m × UAut F m) = 2 ∧
    Group.minSystemNormalizerInterCount (ShearAffineGroup F m ⧸ LSub F m) = 2 ∧
    Group.minSystemNormalizerInterCount
      (ShearAffineGroup F m ⧸ frattini (ShearAffineGroup F m)) = 2 := by
  classical
  have hhyper : Subgroup.hypercenter (BGroup F m × UAut F m) =
      (⊥ : Subgroup (BGroup F m)).prod ⊤ := hypercenter_BGroup_prod_UAut F hm h2
  have hsys_iff : ∀ D : Subgroup (BGroup F m × UAut F m),
      D.IsSystemNormalizer ↔
        ∃ J : Subgroup (BGroup F m), Nat.card J = 2 ∧ D = J.prod ⊤ :=
    systemNormalizer_BGroup_prod_UAut_iff F hm h2
  let eQ := quotientLSubMulEquiv F m h2
  have hcard_hyperQ :
      Nat.card (Subgroup.hypercenter (ShearAffineGroup F m ⧸ LSub F m)) = (Nat.card F) ^ m := by
    have hmap :
        (Subgroup.hypercenter (ShearAffineGroup F m ⧸ LSub F m)).map
          (eQ : (ShearAffineGroup F m ⧸ LSub F m) →* BGroup F m × UAut F m) =
        (⊥ : Subgroup (BGroup F m)).prod ⊤ := by
      rw [Subgroup.map_hypercenter_mulEquiv, hhyper]
    let eSub : ((⊥ : Subgroup (BGroup F m)).prod (⊤ : Subgroup (UAut F m))) ≃ UAut F m :=
      { toFun := fun x ↦ x.1.2
        invFun := fun u ↦ ⟨(1, u), Subgroup.one_mem _, Subgroup.mem_top _⟩
        left_inv := by
          rintro ⟨⟨q, u⟩, hq, _⟩
          change q ∈ (⊥ : Subgroup (BGroup F m)) at hq
          rw [Subgroup.mem_bot] at hq
          subst hq
          rfl
        right_inv := fun _ ↦ rfl }
    have hU : Nat.card (UAut F m) = (Nat.card F) ^ m := by
      rw [Nat.card_congr (uAutMulEquiv F m).toEquiv]
      change Nat.card (XSpace F m) = (Nat.card F) ^ m
      rw [Nat.card_fun, Nat.card_fin]
    have hcard_map :
        Nat.card ((Subgroup.hypercenter (ShearAffineGroup F m ⧸ LSub F m)).map
          (eQ : (ShearAffineGroup F m ⧸ LSub F m) →* BGroup F m × UAut F m)) =
          Nat.card (Subgroup.hypercenter (ShearAffineGroup F m ⧸ LSub F m)) :=
      Nat.card_congr ((eQ.subgroupMap _).symm.toEquiv)
    rw [← hcard_map, hmap, Nat.card_congr eSub, hU]
  have hJ_inj : ∀ x₁ x₂ : XSpace F m,
      (Subgroup.zpowers (bInvElem F m x₁)).prod (⊤ : Subgroup (UAut F m)) =
      (Subgroup.zpowers (bInvElem F m x₂)).prod ⊤ → x₁ = x₂ := by
    intro x₁ x₂ h
    have hmem : (bInvElem F m x₁, (1 : UAut F m)) ∈
        (Subgroup.zpowers (bInvElem F m x₂)).prod (⊤ : Subgroup (UAut F m)) := by
      rw [← h]
      exact ⟨Subgroup.mem_zpowers _, Subgroup.mem_top _⟩
    have hmemB : bInvElem F m x₁ ∈ Subgroup.zpowers (bInvElem F m x₂) := hmem.1
    have hset := zpowers_eq_pair_of_involution (bInvElem_mul_self x₂)
    have hpair : bInvElem F m x₁ = 1 ∨ bInvElem F m x₁ = bInvElem F m x₂ := by
      have := Set.ext_iff.mp hset (bInvElem F m x₁)
      simpa [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff] using this.mp hmemB
    rcases hpair with h1 | h12
    · exact absurd h1 (bInvElem_ne_one x₁)
    · exact bInvElem_injective m h12
  have hcard_sysB :
      Nat.card { D : Subgroup (BGroup F m × UAut F m) // D.IsSystemNormalizer } =
        (Nat.card F) ^ m := by
    let φ : XSpace F m → { D : Subgroup (BGroup F m × UAut F m) // D.IsSystemNormalizer } :=
      fun x ↦ ⟨(Subgroup.zpowers (bInvElem F m x)).prod ⊤,
        (hsys_iff _).mpr ⟨Subgroup.zpowers (bInvElem F m x),
          card_zpowers_of_involution (bInvElem_ne_one x) (bInvElem_mul_self x), rfl⟩⟩
    have hbij : Function.Bijective φ := by
      refine ⟨fun x₁ x₂ h ↦ hJ_inj x₁ x₂ (congrArg Subtype.val h), ?_⟩
      rintro ⟨D, hD⟩
      obtain ⟨J, hJ, rfl⟩ := (hsys_iff D).mp hD
      obtain ⟨x, rfl⟩ := (orderTwo_BGroup_iff h2 J).mp hJ
      exact ⟨x, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective φ hbij)]
    change Nat.card (XSpace F m) = (Nat.card F) ^ m
    rw [Nat.card_fun, Nat.card_fin]
  have hcard_sysQ :
      Nat.card { D : Subgroup (ShearAffineGroup F m ⧸ LSub F m) // D.IsSystemNormalizer } =
        (Nat.card F) ^ m := by
    let ψ : { D : Subgroup (ShearAffineGroup F m ⧸ LSub F m) // D.IsSystemNormalizer } →
        { D : Subgroup (BGroup F m × UAut F m) // D.IsSystemNormalizer } :=
      fun D ↦ ⟨D.1.map (eQ : (ShearAffineGroup F m ⧸ LSub F m) →* BGroup F m × UAut F m),
        (Subgroup.isSystemNormalizer_map_mulEquiv_iff eQ).mpr D.2⟩
    have hbij : Function.Bijective ψ := by
      refine ⟨fun D₁ D₂ h ↦ Subtype.ext (Subgroup.map_injective eQ.injective
        (congrArg Subtype.val h)), ?_⟩
      rintro ⟨D', hD'⟩
      refine ⟨⟨D'.map (eQ.symm : BGroup F m × UAut F m →* ShearAffineGroup F m ⧸ LSub F m),
        (Subgroup.isSystemNormalizer_map_mulEquiv_iff eQ.symm).mpr hD'⟩, Subtype.ext ?_⟩
      have hcomp :
          (eQ : (ShearAffineGroup F m ⧸ LSub F m) →* BGroup F m × UAut F m).comp
            (eQ.symm : BGroup F m × UAut F m →* ShearAffineGroup F m ⧸ LSub F m) =
            MonoidHom.id _ :=
        MonoidHom.ext fun x ↦ eQ.apply_symm_apply x
      change (D'.map (eQ.symm : BGroup F m × UAut F m →* ShearAffineGroup F m ⧸ LSub F m)).map
        (eQ : (ShearAffineGroup F m ⧸ LSub F m) →* BGroup F m × UAut F m) = D'
      rw [Subgroup.map_map, hcomp, Subgroup.map_id]
    exact (Nat.card_congr (Equiv.ofBijective ψ hbij)).trans hcard_sysB
  have hminB : Group.minSystemNormalizerInterCount (BGroup F m × UAut F m) = 2 := by
    let j₀ : Fin m := ⟨0, hm⟩
    let x₁ : XSpace F m := 0
    let x₂ : XSpace F m := Pi.single j₀ (1 : F)
    let D₁ : Subgroup (BGroup F m × UAut F m) := (Subgroup.zpowers (bInvElem F m x₁)).prod ⊤
    let D₂ : Subgroup (BGroup F m × UAut F m) := (Subgroup.zpowers (bInvElem F m x₂)).prod ⊤
    have hD₁_sys : D₁.IsSystemNormalizer :=
      (hsys_iff D₁).mpr ⟨_, card_zpowers_of_involution (bInvElem_ne_one x₁)
        (bInvElem_mul_self x₁), rfl⟩
    have hD₂_sys : D₂.IsSystemNormalizer :=
      (hsys_iff D₂).mpr ⟨_, card_zpowers_of_involution (bInvElem_ne_one x₂)
        (bInvElem_mul_self x₂), rfl⟩
    have hne : D₁ ≠ D₂ := by
      intro h
      have hx12 := hJ_inj x₁ x₂ h
      have hj := congrArg (fun x : XSpace F m ↦ x j₀) hx12
      simp [x₁, x₂] at hj
    have hinter12 : D₁ ⊓ D₂ = Subgroup.hypercenter (BGroup F m × UAut F m) := by
      rw [hhyper]
      ext ⟨q, u⟩
      simp only [D₁, D₂, Subgroup.mem_inf, Subgroup.mem_prod, Subgroup.mem_bot, Subgroup.mem_top,
        and_true]
      constructor
      · rintro ⟨hq₁, hq₂⟩
        have hset₁ := zpowers_eq_pair_of_involution (bInvElem_mul_self x₁)
        have hset₂ := zpowers_eq_pair_of_involution (bInvElem_mul_self x₂)
        have hp₁ : q = 1 ∨ q = bInvElem F m x₁ := by
          have := Set.ext_iff.mp hset₁ q
          simpa [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff] using this.mp hq₁
        have hp₂ : q = 1 ∨ q = bInvElem F m x₂ := by
          have := Set.ext_iff.mp hset₂ q
          simpa [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff] using this.mp hq₂
        rcases hp₁ with rfl | rfl
        · rfl
        · rcases hp₂ with h1 | h12
          · exact h1
          · exfalso
            have hx12 := bInvElem_injective m h12
            have hj := congrArg (fun x : XSpace F m ↦ x j₀) hx12
            simp [x₁, x₂] at hj
      · rintro rfl
        exact ⟨Subgroup.one_mem _, Subgroup.one_mem _⟩
    refine Group.minSystemNormalizerInterCount_eq_of_bounds ?_ ?_
    · refine ⟨{D₁, D₂}, ⟨D₁, Finset.mem_insert_self D₁ {D₂}⟩,
        Finset.card_pair hne, ?_, ?_⟩
      · rintro D hD
        rcases Finset.mem_insert.mp hD with rfl | hD
        · exact hD₁_sys
        · rw [Finset.mem_singleton.mp hD]
          exact hD₂_sys
      · rw [← hinter12]
        ext x
        simp only [Subgroup.mem_iInf, Finset.mem_insert, Finset.mem_singleton,
          forall_eq_or_imp, forall_eq, Subgroup.mem_inf]
    · intro S hS_ne hS_sys hS_inter
      by_contra! hlt
      have hcard1 : S.card = 1 := by
        have := hS_ne.card_pos
        omega
      obtain ⟨D, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hD_sys : D.IsSystemNormalizer := hS_sys D (Finset.mem_singleton_self D)
      obtain ⟨J, hJ, rfl⟩ := (hsys_iff D).mp hD_sys
      obtain ⟨x, rfl⟩ := (orderTwo_BGroup_iff h2 J).mp hJ
      have hDeq : (Subgroup.zpowers (bInvElem F m x)).prod (⊤ : Subgroup (UAut F m)) =
          (⊥ : Subgroup (BGroup F m)).prod ⊤ := by
        rw [← hhyper, ← hS_inter]
        ext y
        simp
      have hmem : (bInvElem F m x, (1 : UAut F m)) ∈
          (⊥ : Subgroup (BGroup F m)).prod (⊤ : Subgroup (UAut F m)) := by
        rw [← hDeq]
        exact ⟨Subgroup.mem_zpowers _, Subgroup.mem_top _⟩
      exact bInvElem_ne_one x hmem.1
  have hminQ : Group.minSystemNormalizerInterCount (ShearAffineGroup F m ⧸ LSub F m) = 2 :=
    (MulEquiv.minSystemNormalizerInterCount_eq eQ).trans hminB
  have hminFrat :
      Group.minSystemNormalizerInterCount
        (ShearAffineGroup F m ⧸ frattini (ShearAffineGroup F m)) = 2 := by
    have hfrat := (prop_frattini F hm h2).1
    let eFrat : (ShearAffineGroup F m ⧸ frattini (ShearAffineGroup F m)) ≃*
        (ShearAffineGroup F m ⧸ LSub F m) := QuotientGroup.quotientMulEquivOfEq hfrat
    exact (MulEquiv.minSystemNormalizerInterCount_eq eFrat).trans hminQ
  exact ⟨hhyper, hcard_hyperQ, hsys_iff, hcard_sysB, hcard_sysQ, hminB, hminQ, hminFrat⟩

/-- For every odd prime power $q$ and integer $m \ge 1$, the quotient `PaperGroup q m hq ⧸ LSub`
has hypercenter of order $q^m$ and $q^m$ system normalizers, and
`Group.minSystemNormalizerInterCount (PaperGroup q m hq ⧸ frattini (PaperGroup q m hq)) = 2`. -/
theorem prop_quotient_primePow {q m : ℕ} (hq : IsPrimePow q) (hodd : Odd q) (hm : 1 ≤ m) :
    Nat.card (Subgroup.hypercenter
      (PaperGroup q m hq ⧸ LSub (PrimePowField q hq) m)) = q ^ m ∧
    Nat.card { D : Subgroup (PaperGroup q m hq ⧸ LSub (PrimePowField q hq) m) //
      D.IsSystemNormalizer } = q ^ m ∧
    Group.minSystemNormalizerInterCount
      (PaperGroup q m hq ⧸ frattini (PaperGroup q m hq)) = 2 := by
  have h := prop_quotient (PrimePowField q hq) hm (two_ne_zero_primePowField hq hodd)
  rw [card_primePowField hq] at h
  exact ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

end QuotientProposition

end Papers.arxiv_2609_22764
