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

public import PaperLib.GroupTheory.Solvable.DerivedLength
public import PaperLib.GroupTheory.Finite.SystemNormalizer.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.SemidirectProduct

import PaperLib.GroupTheory.Finite.SystemNormalizer.Solvable
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Data.ZMod.Basic

/-!
# Construction of the Groups $G_{m,q}$ and System Normalizer Classification

This module formalizes Section 2 and Section 3.1 of Ting Gong, Yuan Lu, Yong Yang, and Michael
Ruofan Zeng, *"On Intersections of System Normalizers"* (`arXiv:2609.22764`):

1. **Order-$2p^r$ system-normalizer characterization**:
   `systemNormalizer_iff_of_card_eq_two_mul_prime_pow` and upper central series stabilization
   helpers (`upperCentralSeries_eq_bot_of_center_eq_bot`, `hypercenter_eq_bot_of_center_eq_bot`,
   `hypercenter_eq_center_of_center_quotient_eq_bot`).
2. **Semidirect product construction**:
   For a field $F$ and $m \in \mathbb{N}$, we construct $\mathsf{X} = F^m$,
   $\mathsf{V} = \mathsf{X} \oplus F$, shear automorphisms
   $u_{\mathbf{b}}(\mathbf{x}, z) = (\mathbf{x}, z + \mathbf{b}\cdot\mathbf{x})$ generating $U$,
   scalar inversion $t(\mathbf{v}) = -\mathbf{v}$, the abelian linear subgroup
   $H = U \sqcup \langle t \rangle \le \mathrm{Aut}(\mathsf{V})$, the affine shear group
   `ShearAffineGroup F m` $= \mathsf{V} \rtimes H$, the subgroup $P = \mathsf{V} \rtimes U$,
   translations $\tau_{\mathbf{v}}$, and the Galois-field specialization `PaperGroup q m hq`.
3. **Structural and system-normalizer classification**:
   `lem_affine` and `lem_affine_primePow` establish that over a finite field $F$ of order $q$ with
   $2 \ne 0$, `ShearAffineGroup F m` is metabelian of order $2q^{2m+1}$ with trivial hypercenter,
   its system normalizers are precisely the $q^{m+1}$ conjugates
   $\tau_{\mathbf{a}} H \tau_{\mathbf{a}}^{-1}$ ($\mathbf{a} \in \mathsf{V}$), and
   `Nat.card {D : Subgroup G // D.IsSystemNormalizer} = q ^ (m + 1)`.

## Main declarations

- `systemNormalizer_iff_of_card_eq_two_mul_prime_pow`,
  `upperCentralSeries_eq_bot_of_center_eq_bot`, `hypercenter_eq_bot_of_center_eq_bot`,
  `hypercenter_eq_center_of_center_quotient_eq_bot`
- `XSpace`, `VSpace`, `shearAut`, `invAut`, `shearHom`, `UAut`, `HAut`, `hAutMulEquiv`,
  `uAutMulEquiv`, `actionHom`, `ShearAffineGroup`, `τ`, `uElem`, `tElem`, `VSub`, `HSub`,
  `PSub`, `TSub`, `zTransHom`, `LSub`, `instMulActionShearAffineGroup`
- `instFiniteShearAffineGroup`, `card_shearAffineGroup`, `isMetabelian_shearAffineGroup`,
  `card_PSub`, `normal_PSub`, `center_shearAffineGroup_eq_bot`,
  `hypercenter_shearAffineGroup_eq_bot`, `lem_affine`
- `PrimePowField`, `card_primePowField`, `two_ne_zero_primePowField`, `PaperGroup`,
  `lem_affine_primePow`

## Source correspondence

- `On_Intersections_of_System_Normalizers_2_.tex`:
  - Section 2, `\label{lem:hall}` (lines 78–96):
    `systemNormalizer_iff_of_card_eq_two_mul_prime_pow`.
  - Section 2, upper central series remarks (lines 98–104):
    `upperCentralSeries_eq_bot_of_center_eq_bot`, `hypercenter_eq_bot_of_center_eq_bot`,
    `hypercenter_eq_center_of_center_quotient_eq_bot`.
  - Section 3.1, `\label{eq:shear}`–`\label{eq:affine}` (lines 109–128):
    `XSpace`, `VSpace`, `shearAut`, `invAut`, `UAut`, `HAut`, `ShearAffineGroup`, `τ`, `uElem`,
    `tElem`, `VSub`, `HSub`, `PSub`, `TSub`, `PrimePowField`, `PaperGroup`.
  - Section 3.1, `\label{lem:affine}` (lines 130–163): `lem_affine`, `lem_affine_primePow`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise commutatorElement

namespace Papers.arxiv_2609_22764

/-! ### 1. Order-$2p^r$ system normalizers and upper central series helpers -/

section Background

/-- Compatibility alias for `PaperLib.Subgroup.IsSystemNormalizer`. -/
abbrev _root_.Subgroup.IsSystemNormalizer {G : Type*} [Group G] (D : Subgroup G) : Prop :=
  PaperLib.Subgroup.IsSystemNormalizer D

/-- If $p$ is an odd prime, $r \ge 1$, and $G$ is a finite group of order $2p^r$ with a normal
subgroup $P \trianglelefteq G$ of order $p^r$, then the system normalizers of $G$ are precisely
$\mathrm{N}_G(T)$ as $T$ ranges over the subgroups of order $2$ in $G$. -/
theorem systemNormalizer_iff_of_card_eq_two_mul_prime_pow
    {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : 1 ≤ r)
    {G : Type*} [Group G] [Finite G] (hcard : Nat.card G = 2 * p ^ r)
    {P : Subgroup G} [P.Normal] (hP : Nat.card P = p ^ r)
    (D : Subgroup G) :
    D.IsSystemNormalizer ↔
      ∃ T : Subgroup G, Nat.card T = 2 ∧ D = Subgroup.normalizer (T : Set G) :=
  PaperLib.Subgroup.isSystemNormalizer_iff_of_card_eq_two_mul_prime_pow hp hp2 hr hcard hP D

/-- If $Z(G) = \bot$, then every term $Z_i(G)$ of the upper central series is trivial. -/
theorem upperCentralSeries_eq_bot_of_center_eq_bot {G : Type*} [Group G]
    (hZ : Subgroup.center G = ⊥) :
    ∀ i : ℕ, Subgroup.upperCentralSeries G i = ⊥
  | 0 => Subgroup.upperCentralSeries_zero G
  | i + 1 => by
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_upperCentralSeries_succ_iff] at hx
    have hcomm : x ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro y
      have hci : ⁅x, y⁆ ∈ Subgroup.upperCentralSeries G i := hx y
      rw [upperCentralSeries_eq_bot_of_center_eq_bot hZ i, Subgroup.mem_bot,
        commutatorElement_def] at hci
      have h1 : x * y * x⁻¹ = y := mul_inv_eq_one.mp hci
      exact (eq_mul_of_mul_inv_eq h1).symm
    rwa [hZ] at hcomm

/-- If $Z(G) = \bot$, then the hypercenter $Z_\infty(G)$ is trivial. -/
theorem hypercenter_eq_bot_of_center_eq_bot {G : Type*} [Group G]
    (hZ : Subgroup.center G = ⊥) :
    Subgroup.hypercenter G = ⊥ := by
  rw [Subgroup.hypercenter_def]
  exact iSup_eq_bot.mpr (upperCentralSeries_eq_bot_of_center_eq_bot hZ)

/-- If $G / Z(G)$ is centerless, then the upper central series stabilizes at $Z_\infty(G) = Z(G)$.
-/
theorem hypercenter_eq_center_of_center_quotient_eq_bot {G : Type*} [Group G]
    (hQ : Subgroup.center (G ⧸ Subgroup.center G) = ⊥) :
    Subgroup.hypercenter G = Subgroup.center G := by
  rw [← Subgroup.comap_hypercenter_quotient_center,
    hypercenter_eq_bot_of_center_eq_bot hQ, MonoidHom.comap_bot, QuotientGroup.ker_mk']

end Background

/-! ### 2. Affine shear groups over arbitrary fields -/

section GroupDefinition

/-- Underlying coordinate space $\mathsf{X} = F^m$. -/
abbrev XSpace (F : Type*) (m : ℕ) := Fin m → F

/-- Underlying translation vector space $\mathsf{V} = \mathsf{X} \oplus F$. -/
abbrev VSpace (F : Type*) (m : ℕ) := (Fin m → F) × F

/-- Shear automorphism $u_{\mathbf{b}}(\mathbf{x}, z) = (\mathbf{x}, z + \mathbf{b}\cdot\mathbf{x})$
viewed in $\mathrm{Aut}(\mathrm{Multiplicative}(\mathsf{V}))$. -/
def shearAut (F : Type*) [Field F] (m : ℕ) (b : XSpace F m) :
    MulAut (Multiplicative (VSpace F m)) where
  toFun u :=
    let v := Multiplicative.toAdd u
    Multiplicative.ofAdd (v.1, v.2 + b ⬝ᵥ v.1)
  invFun u :=
    let v := Multiplicative.toAdd u
    Multiplicative.ofAdd (v.1, v.2 - b ⬝ᵥ v.1)
  left_inv u := by
    apply Multiplicative.toAdd.injective
    ext <;> simp [add_sub_cancel_right]
  right_inv u := by
    apply Multiplicative.toAdd.injective
    ext <;> simp [sub_add_cancel]
  map_mul' u₁ u₂ := by
    apply Multiplicative.toAdd.injective
    ext
    · simp
    · simp only [toAdd_mul, toAdd_ofAdd, Prod.snd_add, Prod.fst_add, dotProduct_add]
      abel_nf

/-- Action of the shear automorphism `shearAut F m b` on a vector `v : VSpace F m`. -/
@[simp]
theorem shearAut_apply {F : Type*} [Field F] {m : ℕ} (b : XSpace F m)
    (v : VSpace F m) :
    Multiplicative.toAdd (shearAut F m b (Multiplicative.ofAdd v)) =
      (v.1, v.2 + b ⬝ᵥ v.1) :=
  rfl

/-- The zero vector induces the identity shear automorphism. -/
@[simp]
theorem shearAut_zero {F : Type*} [Field F] (m : ℕ) :
    shearAut F m 0 = 1 := by
  ext u <;> simp [shearAut]

/-- Adding shear parameters corresponds to composing shear automorphisms. -/
theorem shearAut_add {F : Type*} [Field F] {m : ℕ} (b c : XSpace F m) :
    shearAut F m (b + c) = shearAut F m b * shearAut F m c := by
  ext u
  · rfl
  · simp [shearAut, add_dotProduct]
    abel

/-- The shear map `b ↦ shearAut F m b` is injective. -/
theorem shearAut_injective {F : Type*} [Field F] (m : ℕ) :
    Function.Injective (shearAut F m) := by
  intro b c h
  ext j
  have hv := congrArg
    (fun φ : MulAut (Multiplicative (VSpace F m)) ↦
      (Multiplicative.toAdd (φ (Multiplicative.ofAdd (Pi.single j (1 : F), 0)))).2) h
  simpa [dotProduct_single] using hv

/-- Scalar inversion $t(\mathbf{v}) = -\mathbf{v}$ viewed in
$\mathrm{Aut}(\mathrm{Multiplicative}(\mathsf{V}))$. -/
def invAut (F : Type*) [Field F] (m : ℕ) : MulAut (Multiplicative (VSpace F m)) where
  toFun u := Multiplicative.ofAdd (-Multiplicative.toAdd u)
  invFun u := Multiplicative.ofAdd (-Multiplicative.toAdd u)
  left_inv u := by simp
  right_inv u := by simp
  map_mul' u₁ u₂ := by
    apply Multiplicative.toAdd.injective
    simp [add_comm]

/-- Action of `invAut F m` negates every vector in `VSpace F m`. -/
@[simp]
theorem invAut_apply {F : Type*} [Field F] (m : ℕ) (v : VSpace F m) :
    Multiplicative.toAdd (invAut F m (Multiplicative.ofAdd v)) = -v :=
  rfl

/-- The scalar inversion `invAut F m` is an involution. -/
@[simp]
theorem invAut_mul_invAut {F : Type*} [Field F] (m : ℕ) :
    invAut F m * invAut F m = 1 := by
  ext u <;> simp [invAut]

/-- Scalar inversion commutes with every shear automorphism. -/
theorem invAut_commute_shearAut {F : Type*} [Field F] (m : ℕ) (b : XSpace F m) :
    Commute (invAut F m) (shearAut F m b) := by
  ext u
  · rfl
  · simp [invAut, shearAut, sub_eq_add_neg, add_comm]

/-- Over a field with `2 ≠ 0`, scalar inversion `invAut F m` is nontrivial. -/
theorem invAut_ne_one {F : Type*} [Field F] (m : ℕ) (h2 : (2 : F) ≠ 0) :
    invAut F m ≠ 1 := by
  intro h
  have hv := congrArg
    (fun φ : MulAut (Multiplicative (VSpace F m)) ↦
      (Multiplicative.toAdd (φ (Multiplicative.ofAdd (0, 1)))).2) h
  simp only [invAut_apply, Prod.snd_neg, MulAut.one_apply, toAdd_ofAdd] at hv
  have h20 : (2 : F) = 0 := by
    rw [← one_add_one_eq_two]
    exact eq_neg_iff_add_eq_zero.mp hv.symm
  exact h2 h20

/-- Group homomorphism $\mathsf{X} \to^* \mathrm{Aut}(\mathsf{V})$ sending
$\mathbf{b} \mapsto u_{\mathbf{b}}$. -/
def shearHom (F : Type*) [Field F] (m : ℕ) :
    Multiplicative (XSpace F m) →* MulAut (Multiplicative (VSpace F m)) where
  toFun b := shearAut F m (Multiplicative.toAdd b)
  map_one' := shearAut_zero m
  map_mul' b c := shearAut_add (Multiplicative.toAdd b) (Multiplicative.toAdd c)

/-- Value of `shearHom F m` at `b`. -/
@[simp]
theorem shearHom_apply {F : Type*} [Field F] (m : ℕ) (b : Multiplicative (XSpace F m)) :
    shearHom F m b = shearAut F m (Multiplicative.toAdd b) :=
  rfl

/-- The homomorphism `shearHom F m` is injective. -/
theorem shearHom_injective {F : Type*} [Field F] (m : ℕ) :
    Function.Injective (shearHom F m) :=
  fun _ _ h ↦ Multiplicative.toAdd.injective (shearAut_injective m h)

/-- The shear subgroup $U = \{u_{\mathbf{b}} : \mathbf{b} \in \mathsf{X}\} \le
\mathrm{Aut}(\mathsf{V})$. -/
def UAut (F : Type*) [Field F] (m : ℕ) : Subgroup (MulAut (Multiplicative (VSpace F m))) :=
  (shearHom F m).range

/-- The abelian linear subgroup $H = U \sqcup \langle t \rangle \le
\mathrm{Aut}(\mathsf{V})$. -/
def HAut (F : Type*) [Field F] (m : ℕ) : Subgroup (MulAut (Multiplicative (VSpace F m))) :=
  UAut F m ⊔ Subgroup.zpowers (invAut F m)

/-- Membership characterization for `UAut F m`. -/
theorem mem_UAut_iff {F : Type*} [Field F] {m : ℕ}
    {φ : MulAut (Multiplicative (VSpace F m))} :
    φ ∈ UAut F m ↔ ∃ b : XSpace F m, shearAut F m b = φ :=
  ⟨fun ⟨b, hb⟩ ↦ ⟨Multiplicative.toAdd b, hb⟩, fun ⟨b, hb⟩ ↦ ⟨Multiplicative.ofAdd b, hb⟩⟩

/-- Every shear automorphism belongs to `HAut F m`. -/
theorem shearAut_mem_HAut {F : Type*} [Field F] (m : ℕ) (b : XSpace F m) :
    shearAut F m b ∈ HAut F m :=
  Subgroup.mem_sup_left (mem_UAut_iff.mpr ⟨b, rfl⟩)

/-- The scalar inversion automorphism belongs to `HAut F m`. -/
theorem invAut_mem_HAut {F : Type*} [Field F] (m : ℕ) :
    invAut F m ∈ HAut F m :=
  Subgroup.mem_sup_right (Subgroup.mem_zpowers (invAut F m))

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  rcases (by omega : x.val = 0 ∨ x.val = 1) with h | h
  · exact Or.inl (ZMod.val_injective 2 (h.trans ZMod.val_zero.symm))
  · exact Or.inr (ZMod.val_injective 2 (h.trans (ZMod.val_one 2).symm))

/-- Homomorphism from `Multiplicative (ZMod 2)` generated by an involution. -/
def zmodTwoPowHom {G : Type*} [Group G] (t : G) (ht : t * t = 1) :
    Multiplicative (ZMod 2) →* G where
  toFun s := t ^ (Multiplicative.toAdd s).val
  map_one' := by simp
  map_mul' s₁ s₂ := by
    change t ^ ((Multiplicative.toAdd s₁ + Multiplicative.toAdd s₂).val) =
      t ^ (Multiplicative.toAdd s₁).val * t ^ (Multiplicative.toAdd s₂).val
    rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd s₁) with ha | ha <;>
      rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd s₂) with hb | hb
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
    · have h11 : ((1 : ZMod 2) + 1).val = 0 := by decide
      have h1 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
      simp [ha, hb, h11, h1, ht]

/-- Value of `zmodTwoPowHom t ht` at `s`. -/
@[simp]
theorem zmodTwoPowHom_apply {G : Type*} [Group G] (t : G) (ht : t * t = 1)
    (s : Multiplicative (ZMod 2)) :
    zmodTwoPowHom t ht s = t ^ (Multiplicative.toAdd s).val :=
  rfl

/-- Product homomorphism parametrizing `HAut F m` by `XSpace F m × ZMod 2`. -/
def hAutPairHom (F : Type*) [Field F] (m : ℕ) :
    Multiplicative (XSpace F m) × Multiplicative (ZMod 2) →*
      MulAut (Multiplicative (VSpace F m)) where
  toFun p := shearHom F m p.1 * zmodTwoPowHom (invAut F m) (invAut_mul_invAut m) p.2
  map_one' := by simp
  map_mul' p₁ p₂ := by
    have hcomm : Commute (zmodTwoPowHom (invAut F m) (invAut_mul_invAut m) p₁.2)
        (shearHom F m p₂.1) := by
      rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd p₁.2) with hp | hp
      · simp [zmodTwoPowHom, hp]
      · have h1 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
        simpa [zmodTwoPowHom, hp, h1] using
          invAut_commute_shearAut m (Multiplicative.toAdd p₂.1)
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    calc shearHom F m p₁.1 * shearHom F m p₂.1 *
          (zmodTwoPowHom (invAut F m) (invAut_mul_invAut m) p₁.2 *
            zmodTwoPowHom (invAut F m) (invAut_mul_invAut m) p₂.2)
        = shearHom F m p₁.1 *
            (shearHom F m p₂.1 * zmodTwoPowHom (invAut F m) (invAut_mul_invAut m) p₁.2) *
            zmodTwoPowHom (invAut F m) (invAut_mul_invAut m) p₂.2 := by group
      _ = shearHom F m p₁.1 *
            (zmodTwoPowHom (invAut F m) (invAut_mul_invAut m) p₁.2 * shearHom F m p₂.1) *
            zmodTwoPowHom (invAut F m) (invAut_mul_invAut m) p₂.2 := by rw [hcomm.eq]
      _ = shearHom F m p₁.1 * zmodTwoPowHom (invAut F m) (invAut_mul_invAut m) p₁.2 *
            (shearHom F m p₂.1 * zmodTwoPowHom (invAut F m) (invAut_mul_invAut m) p₂.2) := by
          group

/-- Value of `hAutPairHom F m` on a pair `(b, s)`. -/
@[simp]
theorem hAutPairHom_apply (F : Type*) [Field F] (m : ℕ)
    (p : Multiplicative (XSpace F m) × Multiplicative (ZMod 2)) :
    hAutPairHom F m p =
      shearHom F m p.1 * zmodTwoPowHom (invAut F m) (invAut_mul_invAut m) p.2 :=
  rfl

/-- The range of `hAutPairHom F m` equals `HAut F m`. -/
theorem range_hAutPairHom (F : Type*) [Field F] (m : ℕ) :
    (hAutPairHom F m).range = HAut F m := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨⟨b, s⟩, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨b, rfl⟩)
      (Subgroup.mem_sup_right (pow_mem (Subgroup.mem_zpowers (invAut F m)) _))
  · rintro _ ⟨b, rfl⟩
    exact ⟨⟨b, 1⟩, by simp⟩
  · rw [Subgroup.zpowers_le]
    refine ⟨⟨1, Multiplicative.ofAdd 1⟩, ?_⟩
    have h1 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
    simp [h1]

/-- When `(2 : F) ≠ 0`, `hAutPairHom F m` is injective. -/
theorem injective_hAutPairHom (F : Type*) [Field F] (m : ℕ) (h2 : (2 : F) ≠ 0) :
    Function.Injective (hAutPairHom F m) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  rintro ⟨b, s⟩ hker
  rw [MonoidHom.mem_ker] at hker
  have hs0 : Multiplicative.toAdd s = 0 := by
    rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd s) with h | hs1
    · exact h
    · have h1 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
      have heq : shearAut F m (Multiplicative.toAdd b) * invAut F m = 1 := by
        simpa [hs1, h1] using hker
      have hv := congrArg
        (fun φ : MulAut (Multiplicative (VSpace F m)) ↦
          (Multiplicative.toAdd (φ (Multiplicative.ofAdd (0, 1)))).2) heq
      simp only [MulAut.mul_apply, MulAut.one_apply, toAdd_ofAdd] at hv
      change (Multiplicative.toAdd (shearAut F m (Multiplicative.toAdd b)
        (Multiplicative.ofAdd (-((0 : XSpace F m), (1 : F)))))).2 = 1 at hv
      rw [shearAut_apply] at hv
      simp only [Prod.fst_neg, neg_zero, dotProduct_zero, Prod.snd_neg, add_zero] at hv
      have h20 : (2 : F) = 0 := by
        rw [← one_add_one_eq_two]
        exact eq_neg_iff_add_eq_zero.mp hv.symm
      exact absurd h20 h2
  have hb1 : b = 1 := by
    have heq : shearHom F m b = 1 := by simpa [hs0] using hker
    exact shearHom_injective m (heq.trans (map_one (shearHom F m)).symm)
  have hs1 : s = 1 := Multiplicative.toAdd.injective hs0
  exact Prod.ext hb1 hs1

/-- Canonical isomorphism $H \simeq^* \mathsf{X} \times (\mathbb{Z}/2\mathbb{Z})$ (written
multiplicatively) when $2 \ne 0$ in $F$. -/
noncomputable def hAutMulEquiv (F : Type*) [Field F] (m : ℕ) (h2 : (2 : F) ≠ 0) :
    HAut F m ≃* Multiplicative (XSpace F m) × Multiplicative (ZMod 2) :=
  let φ : Multiplicative (XSpace F m) × Multiplicative (ZMod 2) →* HAut F m :=
    (hAutPairHom F m).codRestrict (HAut F m) fun p ↦ (range_hAutPairHom F m) ▸ ⟨p, rfl⟩
  (MulEquiv.ofBijective φ
    ⟨fun _ _ h ↦ injective_hAutPairHom F m h2 (congrArg Subtype.val h),
     fun ⟨ψ, hψ⟩ ↦ by
       obtain ⟨p, hp⟩ := (range_hAutPairHom F m).symm ▸ hψ
       exact ⟨p, Subtype.ext hp⟩⟩).symm

/-- Canonical isomorphism $U \simeq^* \mathsf{X}$ (written multiplicatively). -/
noncomputable def uAutMulEquiv (F : Type*) [Field F] (m : ℕ) :
    UAut F m ≃* Multiplicative (XSpace F m) :=
  let φ : Multiplicative (XSpace F m) →* UAut F m :=
    (shearHom F m).codRestrict (UAut F m) fun b ↦ ⟨b, rfl⟩
  (MulEquiv.ofBijective φ
    ⟨fun _ _ h ↦ shearHom_injective m (congrArg Subtype.val h),
     fun ⟨_, b, rfl⟩ ↦ ⟨b, rfl⟩⟩).symm

/-- When `(2 : F) ≠ 0`, `HAut F m` is commutative. -/
theorem isMulCommutative_HAut (F : Type*) [Field F] (m : ℕ) (h2 : (2 : F) ≠ 0) :
    IsMulCommutative (HAut F m) := by
  let e := hAutMulEquiv F m h2
  refine ⟨⟨fun a b ↦ e.injective ?_⟩⟩
  rw [map_mul, map_mul, mul_comm]

/-- Action homomorphism `HAut F m →* MulAut (Multiplicative (VSpace F m))` defining the semidirect
product `ShearAffineGroup F m`. -/
def actionHom (F : Type*) [Field F] (m : ℕ) :
    HAut F m →* MulAut (Multiplicative (VSpace F m)) :=
  (HAut F m).subtype

/-- Underlying automorphism of `actionHom F m h`. -/
@[simp]
theorem actionHom_apply (F : Type*) [Field F] (m : ℕ) (h : HAut F m) :
    actionHom F m h = h.1 :=
  rfl

/-- Semidirect product $\mathsf{V} \rtimes H$ over a field $F$ and dimension $m$. -/
abbrev ShearAffineGroup (F : Type*) [Field F] (m : ℕ) : Type _ :=
  Multiplicative (VSpace F m) ⋊[actionHom F m] HAut F m

/-- Translation element $\tau_{\mathbf{v}} = (\mathbf{v}, 1)$ in `ShearAffineGroup F m`. -/
def τ (F : Type*) [Field F] (m : ℕ) (v : VSpace F m) : ShearAffineGroup F m :=
  SemidirectProduct.inl (Multiplicative.ofAdd v)

/-- Shear element $(\mathbf{0}, u_{\mathbf{b}})$ in `ShearAffineGroup F m`. -/
def uElem (F : Type*) [Field F] (m : ℕ) (b : XSpace F m) : ShearAffineGroup F m :=
  SemidirectProduct.inr ⟨shearAut F m b, shearAut_mem_HAut m b⟩

/-- Scalar inversion element $(\mathbf{0}, t)$ in `ShearAffineGroup F m`. -/
def tElem (F : Type*) [Field F] (m : ℕ) : ShearAffineGroup F m :=
  SemidirectProduct.inr ⟨invAut F m, invAut_mem_HAut m⟩

/-- Translation normal subgroup $\mathsf{V}$ of `ShearAffineGroup F m`. -/
def VSub (F : Type*) [Field F] (m : ℕ) : Subgroup (ShearAffineGroup F m) :=
  (SemidirectProduct.inl (φ := actionHom F m)).range

/-- Linear complement subgroup $H$ of `ShearAffineGroup F m`. -/
def HSub (F : Type*) [Field F] (m : ℕ) : Subgroup (ShearAffineGroup F m) :=
  (SemidirectProduct.inr (φ := actionHom F m)).range

/-- Subgroup $\mathsf{V} \rtimes U$ of `ShearAffineGroup F m`. -/
def PSub (F : Type*) [Field F] (m : ℕ) : Subgroup (ShearAffineGroup F m) :=
  Subgroup.comap ((HAut F m).subtype.comp (SemidirectProduct.rightHom (φ := actionHom F m)))
    (UAut F m)

/-- Cyclic subgroup $\langle (\mathbf{0}, t) \rangle$ of `ShearAffineGroup F m` (of order $2$ when
$2 \ne 0$ in $F$). -/
def TSub (F : Type*) [Field F] (m : ℕ) : Subgroup (ShearAffineGroup F m) :=
  Subgroup.zpowers (tElem F m)

/-- Homomorphism embedding `Multiplicative F` onto the vertical translation subgroup
`LSub F m` of `ShearAffineGroup F m`. -/
def zTransHom (F : Type*) [Field F] (m : ℕ) :
    Multiplicative F →* ShearAffineGroup F m where
  toFun z := τ F m (0, Multiplicative.toAdd z)
  map_one' := rfl
  map_mul' a b := by
    ext <;> simp [τ]

/-- Vertical translation subgroup $L = \{\tau_{(\mathbf{0}, z)} : z \in F\}$ of
`ShearAffineGroup F m`. -/
def LSub (F : Type*) [Field F] (m : ℕ) : Subgroup (ShearAffineGroup F m) :=
  (zTransHom F m).range

/-- Left semidirect-product component of `τ F m v`. -/
@[simp]
theorem left_τ {F : Type*} [Field F] {m : ℕ} (v : VSpace F m) :
    (τ F m v).left = Multiplicative.ofAdd v :=
  rfl

/-- Right semidirect-product component of `τ F m v`. -/
@[simp]
theorem right_τ {F : Type*} [Field F] {m : ℕ} (v : VSpace F m) :
    (τ F m v).right = 1 :=
  rfl

/-- Vector addition translates into multiplication of `τ F m`. -/
theorem τ_add {F : Type*} [Field F] {m : ℕ} (v w : VSpace F m) :
    τ F m (v + w) = τ F m v * τ F m w := by
  ext <;> simp [τ]

/-- The zero vector maps to the identity element under `τ F m`. -/
@[simp]
theorem τ_zero {F : Type*} [Field F] (m : ℕ) :
    τ F m 0 = 1 :=
  rfl

/-- Negating the translation vector inverts `τ F m v`. -/
@[simp]
theorem inv_τ {F : Type*} [Field F] {m : ℕ} (v : VSpace F m) :
    (τ F m v)⁻¹ = τ F m (-v) := by
  ext <;> simp [τ]

/-- The translation map `v ↦ τ F m v` is injective. -/
theorem τ_injective {F : Type*} [Field F] (m : ℕ) :
    Function.Injective (τ F m) :=
  fun _ _ h ↦ Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective h)

/-- The element `tElem F m` squares to the identity. -/
@[simp]
theorem tElem_mul_tElem {F : Type*} [Field F] (m : ℕ) :
    tElem F m * tElem F m = 1 := by
  ext <;> simp [tElem]

/-- Membership characterization for `LSub F m`. -/
theorem mem_LSub_iff {F : Type*} [Field F] {m : ℕ} {g : ShearAffineGroup F m} :
    g ∈ LSub F m ↔ ∃ z : F, g = τ F m (0, z) := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨Multiplicative.toAdd z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨Multiplicative.ofAdd z, rfl⟩

/-- Natural affine action of `ShearAffineGroup F m` on `VSpace F m`. -/
instance instMulActionShearAffineGroup (F : Type*) [Field F] (m : ℕ) :
    MulAction (ShearAffineGroup F m) (VSpace F m) where
  smul g a :=
    Multiplicative.toAdd g.left + Multiplicative.toAdd (g.right.1 (Multiplicative.ofAdd a))
  one_smul a := by
    change Multiplicative.toAdd (1 : Multiplicative (VSpace F m)) +
      Multiplicative.toAdd ((1 : HAut F m).1 (Multiplicative.ofAdd a)) = a
    simp
  mul_smul g₁ g₂ a := by
    change Multiplicative.toAdd (g₁.left * g₁.right.1 g₂.left) +
        Multiplicative.toAdd ((g₁.right * g₂.right).1 (Multiplicative.ofAdd a)) =
      Multiplicative.toAdd g₁.left +
        Multiplicative.toAdd (g₁.right.1 (Multiplicative.ofAdd (Multiplicative.toAdd g₂.left +
          Multiplicative.toAdd (g₂.right.1 (Multiplicative.ofAdd a)))))
    simp [toAdd_mul, Subgroup.coe_mul, MulAut.mul_apply, ofAdd_add, add_assoc]

/-- Explicit formula for the affine action `g • a` of `ShearAffineGroup F m` on `VSpace F m`. -/
theorem smul_def {F : Type*} [Field F] {m : ℕ} (g : ShearAffineGroup F m) (a : VSpace F m) :
    g • a =
      Multiplicative.toAdd g.left + Multiplicative.toAdd (g.right.1 (Multiplicative.ofAdd a)) :=
  rfl

/-- Translation action of `τ F m v` on `a : VSpace F m`. -/
@[simp]
theorem τ_smul {F : Type*} [Field F] {m : ℕ} (v a : VSpace F m) :
    τ F m v • a = v + a := by
  simp [smul_def, τ]

/-- Shear action of `uElem F m b` on `v : VSpace F m`. -/
@[simp]
theorem uElem_smul {F : Type*} [Field F] {m : ℕ} (b : XSpace F m) (v : VSpace F m) :
    uElem F m b • v = (v.1, v.2 + b ⬝ᵥ v.1) := by
  simp [smul_def, uElem]

/-- Negation action of `tElem F m` on `v : VSpace F m`. -/
@[simp]
theorem tElem_smul {F : Type*} [Field F] {m : ℕ} (v : VSpace F m) :
    tElem F m • v = -v := by
  simp [smul_def, tElem]

/-- Membership in `HSub F m` in terms of the left semidirect-product component. -/
theorem mem_HSub_iff {F : Type*} [Field F] {m : ℕ} {g : ShearAffineGroup F m} :
    g ∈ HSub F m ↔ g.left = 1 := by
  constructor
  · rintro ⟨h, rfl⟩
    rfl
  · intro h
    exact ⟨g.right, SemidirectProduct.ext h.symm rfl⟩

/-- `HSub F m` is the stabilizer of `0 : VSpace F m` under the affine action. -/
theorem mem_HSub_iff_smul_zero {F : Type*} [Field F] {m : ℕ} {g : ShearAffineGroup F m} :
    g ∈ HSub F m ↔ g • (0 : VSpace F m) = 0 := by
  rw [mem_HSub_iff]
  simp only [smul_def, ofAdd_zero, map_one, toAdd_one, add_zero]
  exact ⟨fun h ↦ by simp [h], fun h ↦ Multiplicative.toAdd.injective (by simpa using h)⟩

private lemma mem_conj_smul_iff {G : Type*} [Group G] (g : G) (K : Subgroup G) (x : G) :
    x ∈ MulAut.conj g • K ↔ g⁻¹ * x * g ∈ K := by
  change x ∈ K.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * x * g ∈ K
  rw [Subgroup.mem_map_equiv]
  rfl

/-- The conjugate `MulAut.conj (τ F m a) • HSub F m` is the point stabilizer of `a : VSpace F m`.
-/
theorem mem_conj_τ_HSub_iff {F : Type*} [Field F] {m : ℕ} (a : VSpace F m)
    (g : ShearAffineGroup F m) :
    g ∈ MulAut.conj (τ F m a) • HSub F m ↔ g • a = a := by
  rw [mem_conj_smul_iff, mem_HSub_iff_smul_zero, mul_smul, mul_smul, τ_smul, add_zero, inv_τ,
    τ_smul, neg_add_eq_zero, eq_comm]

/-- When `(2 : F) ≠ 0`, distinct vectors `a₁, a₂ : VSpace F m` give distinct conjugates of
`HSub F m` by translations. -/
theorem conj_τ_HSub_inj {F : Type*} [Field F] {m : ℕ} (h2 : (2 : F) ≠ 0)
    {a₁ a₂ : VSpace F m} :
    MulAut.conj (τ F m a₁) • HSub F m = MulAut.conj (τ F m a₂) • HSub F m ↔ a₁ = a₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  let g : ShearAffineGroup F m := MulAut.conj (τ F m a₁) (tElem F m)
  have hg₁ : g ∈ MulAut.conj (τ F m a₁) • HSub F m := by
    rw [mem_conj_smul_iff]
    simp [g, mem_HSub_iff, tElem]
  have hg₂ : g ∈ MulAut.conj (τ F m a₂) • HSub F m := heq ▸ hg₁
  rw [mem_conj_τ_HSub_iff] at hg₂
  have hg_val : g • a₂ = 2 • a₁ - a₂ := by
    simp only [g, MulAut.conj_apply, mul_smul, inv_τ, τ_smul, tElem_smul]
    rw [two_nsmul, sub_eq_add_neg]
    abel
  have h2a : 2 • a₁ = 2 • a₂ := by
    have hdiff : 2 • a₁ - a₂ = a₂ := hg_val.symm.trans hg₂
    exact eq_add_of_sub_eq hdiff |>.trans (two_nsmul a₂).symm
  ext j
  · have h1 : (2 : F) * a₁.1 j = (2 : F) * a₂.1 j := by
      have := congrArg (fun v : VSpace F m ↦ v.1 j) h2a
      simpa [two_nsmul, two_mul] using this
    exact mul_left_cancel₀ h2 h1
  · have h1 : (2 : F) * a₁.2 = (2 : F) * a₂.2 := by
      have := congrArg (fun v : VSpace F m ↦ v.2) h2a
      simpa [two_nsmul, two_mul] using this
    exact mul_left_cancel₀ h2 h1

end GroupDefinition

/-! ### 3. Structural classification and prime-power specialization -/

section AffineLemma

private def semidirectProductEquivProd {N G : Type*} [Group N] [Group G]
    (φ : G →* MulAut N) : (N ⋊[φ] G) ≃ N × G where
  toFun x := (x.left, x.right)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finiteness of `ShearAffineGroup F m` over any finite field `F`. -/
instance instFiniteShearAffineGroup (F : Type*) [Field F] [Finite F] (m : ℕ) :
    Finite (ShearAffineGroup F m) :=
  Finite.of_equiv _ (semidirectProductEquivProd (actionHom F m)).symm

/-- Cardinality of `ShearAffineGroup F m` is `2 * (Nat.card F) ^ (2 * m + 1)` when
`(2 : F) ≠ 0`. -/
theorem card_shearAffineGroup (F : Type*) [Field F] (m : ℕ) (h2 : (2 : F) ≠ 0) :
    Nat.card (ShearAffineGroup F m) = 2 * (Nat.card F) ^ (2 * m + 1) := by
  have hcardV : Nat.card (Multiplicative (VSpace F m)) = (Nat.card F) ^ (m + 1) := by
    change Nat.card (VSpace F m) = (Nat.card F) ^ (m + 1)
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, pow_succ]
  have hcardH : Nat.card (HAut F m) = 2 * (Nat.card F) ^ m := by
    rw [Nat.card_congr (hAutMulEquiv F m h2).toEquiv, Nat.card_prod]
    change Nat.card (XSpace F m) * Nat.card (ZMod 2) = 2 * (Nat.card F) ^ m
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod 2, mul_comm]
  change Nat.card (Multiplicative (VSpace F m) ⋊[actionHom F m] HAut F m) = _
  rw [Nat.card_congr (semidirectProductEquivProd (actionHom F m)), Nat.card_prod, hcardV, hcardH]
  ring

/-- `ShearAffineGroup F m` is metabelian whenever `(2 : F) ≠ 0`. -/
theorem isMetabelian_shearAffineGroup (F : Type*) [Field F] (m : ℕ) (h2 : (2 : F) ≠ 0) :
    Group.IsMetabelian (ShearAffineGroup F m) := by
  rw [Group.isMetabelian_iff_isMulCommutative_commutator]
  let π : ShearAffineGroup F m →* HAut F m := SemidirectProduct.rightHom
  have hcommQ : IsMulCommutative (ShearAffineGroup F m ⧸ π.ker) := by
    have e : ShearAffineGroup F m ⧸ π.ker ≃* HAut F m :=
      QuotientGroup.quotientKerEquivOfSurjective π SemidirectProduct.rightHom_surjective
    have hH : IsMulCommutative (HAut F m) := isMulCommutative_HAut F m h2
    exact ⟨⟨fun a b ↦
      e.injective ((map_mul e a b).trans ((hH.1.comm (e a) (e b)).trans (map_mul e b a).symm))⟩⟩
  have hle : _root_.commutator (ShearAffineGroup F m) ≤ π.ker :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hcommQ
  have hcommKer : IsMulCommutative π.ker := by
    refine ⟨⟨fun a b ↦ Subtype.ext (SemidirectProduct.ext ?_ ?_)⟩⟩
    · have ha : a.1.right = 1 := a.2
      have hb : b.1.right = 1 := b.2
      simp only [Subgroup.coe_mul, SemidirectProduct.mul_left, ha, hb, map_one, MulAut.one_apply]
      exact mul_comm a.1.left b.1.left
    · have ha : a.1.right = 1 := a.2
      have hb : b.1.right = 1 := b.2
      simp [ha, hb]
  refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
  simpa [Subgroup.coe_mul] using
    congrArg Subtype.val (hcommKer.1.comm ⟨a.1, hle a.2⟩ ⟨b.1, hle b.2⟩)

private def pSubEquivProd (F : Type*) [Field F] (m : ℕ) :
    PSub F m ≃ Multiplicative (VSpace F m) × UAut F m where
  toFun g := (g.1.left, ⟨g.1.right.1, g.2⟩)
  invFun p := ⟨⟨p.1, ⟨p.2.1, Subgroup.mem_sup_left p.2.2⟩⟩, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Cardinality of `PSub F m` is `(Nat.card F) ^ (2 * m + 1)`. -/
theorem card_PSub (F : Type*) [Field F] (m : ℕ) :
    Nat.card (PSub F m) = (Nat.card F) ^ (2 * m + 1) := by
  have hcardV : Nat.card (Multiplicative (VSpace F m)) = (Nat.card F) ^ (m + 1) := by
    change Nat.card (VSpace F m) = (Nat.card F) ^ (m + 1)
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, pow_succ]
  have hcardU : Nat.card (UAut F m) = (Nat.card F) ^ m := by
    rw [Nat.card_congr (uAutMulEquiv F m).toEquiv]
    change Nat.card (XSpace F m) = (Nat.card F) ^ m
    rw [Nat.card_fun, Nat.card_fin]
  rw [Nat.card_congr (pSubEquivProd F m), Nat.card_prod, hcardV, hcardU, ← pow_add]
  congr 1
  ring

/-- The subgroup `PSub F m` is normal in `ShearAffineGroup F m` whenever `(2 : F) ≠ 0`. -/
theorem normal_PSub (F : Type*) [Field F] (m : ℕ) (h2 : (2 : F) ≠ 0) :
    (PSub F m).Normal := by
  have _ : IsMulCommutative (HAut F m) := isMulCommutative_HAut F m h2
  have hU_in_H : ((UAut F m).subgroupOf (HAut F m)).Normal :=
    Subgroup.normal_of_isMulCommutative _
  exact hU_in_H.comap (SemidirectProduct.rightHom (φ := actionHom F m))

/-- `ShearAffineGroup F m` has trivial center whenever `(2 : F) ≠ 0`. -/
theorem center_shearAffineGroup_eq_bot (F : Type*) [Field F] (m : ℕ) (h2 : (2 : F) ≠ 0) :
    Subgroup.center (ShearAffineGroup F m) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_center_iff] at hg
  have hact_triv : ∀ w : VSpace F m,
      Multiplicative.toAdd (g.right.1 (Multiplicative.ofAdd w)) = w := by
    intro w
    have hcomm := hg (τ F m w)
    have hleft := congrArg (fun x : ShearAffineGroup F m ↦ Multiplicative.toAdd x.left) hcomm
    simp only [SemidirectProduct.mul_left, left_τ, right_τ, map_one, MulAut.one_apply,
      toAdd_mul, actionHom, Subgroup.coe_subtype] at hleft
    have hleft' : Multiplicative.toAdd g.left + w =
        Multiplicative.toAdd g.left + Multiplicative.toAdd (g.right.1 (Multiplicative.ofAdd w)) :=
      (add_comm w _).symm.trans hleft
    exact (add_left_cancel hleft').symm
  obtain ⟨⟨b, s⟩, hs⟩ := (hAutMulEquiv F m h2).symm.surjective g.right
  have hgr : g.right.1 = hAutPairHom F m (b, s) := congrArg Subtype.val hs.symm
  have hs0 : Multiplicative.toAdd s = 0 := by
    rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd s) with h | hs1
    · exact h
    · have h1 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
      have h01 := congrArg Prod.snd (hact_triv (0, 1))
      rw [hgr] at h01
      simp only [hAutPairHom, MonoidHom.coe_mk, OneHom.coe_mk, MulAut.mul_apply,
        zmodTwoPowHom, hs1, h1, pow_one] at h01
      change (Multiplicative.toAdd (shearAut F m (Multiplicative.toAdd b)
        (Multiplicative.ofAdd (-((0 : XSpace F m), (1 : F)))))).2 = 1 at h01
      rw [shearAut_apply] at h01
      simp only [Prod.fst_neg, neg_zero, dotProduct_zero, Prod.snd_neg, add_zero] at h01
      have h20 : (2 : F) = 0 := by
        rw [← one_add_one_eq_two]
        exact eq_neg_iff_add_eq_zero.mp h01.symm
      exact absurd h20 h2
  have hb0 : Multiplicative.toAdd b = 0 := by
    ext j
    have hj := congrArg Prod.snd (hact_triv (Pi.single j (1 : F), 0))
    rw [hgr] at hj
    simp only [hAutPairHom, MonoidHom.coe_mk, OneHom.coe_mk, zmodTwoPowHom, hs0, ZMod.val_zero,
      pow_zero, shearHom_apply, shearAut_apply, dotProduct_single, mul_one, zero_add] at hj
    exact hj
  have hright1 : g.right = 1 := by
    apply Subtype.ext
    rw [hgr]
    simp [hAutPairHom, zmodTwoPowHom, hs0, hb0]
  have hcomm_t := hg (tElem F m)
  have hleft_t := congrArg (fun x : ShearAffineGroup F m ↦ Multiplicative.toAdd x.left) hcomm_t
  change Multiplicative.toAdd (1 * invAut F m g.left) =
    Multiplicative.toAdd (g.left * g.right.1 1) at hleft_t
  simp only [one_mul, map_one, mul_one] at hleft_t
  have hneg : -Multiplicative.toAdd g.left = Multiplicative.toAdd g.left := by
    simpa [invAut] using hleft_t
  have hleft1 : g.left = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_one]
    ext j
    · have h1 : (2 : F) * (Multiplicative.toAdd g.left).1 j = 0 := by
        rw [← one_add_one_eq_two, add_mul, one_mul]
        exact eq_neg_iff_add_eq_zero.mp (congrArg (fun v : VSpace F m ↦ v.1 j) hneg).symm
      exact (mul_eq_zero.mp h1).resolve_left h2
    · have h1 : (2 : F) * (Multiplicative.toAdd g.left).2 = 0 := by
        rw [← one_add_one_eq_two, add_mul, one_mul]
        exact eq_neg_iff_add_eq_zero.mp (congrArg (fun v : VSpace F m ↦ v.2) hneg).symm
      exact (mul_eq_zero.mp h1).resolve_left h2
  exact SemidirectProduct.ext hleft1 hright1

/-- `ShearAffineGroup F m` has trivial hypercenter whenever `(2 : F) ≠ 0`. -/
theorem hypercenter_shearAffineGroup_eq_bot (F : Type*) [Field F] (m : ℕ) (h2 : (2 : F) ≠ 0) :
    Subgroup.hypercenter (ShearAffineGroup F m) = ⊥ :=
  hypercenter_eq_bot_of_center_eq_bot (center_shearAffineGroup_eq_bot F m h2)

private lemma eq_conj_τ_tElem_of_sq_eq_one {F : Type*} [Field F] {m : ℕ} (h2 : (2 : F) ≠ 0)
    {g : ShearAffineGroup F m} (hg1 : g ≠ 1) (hg2 : g * g = 1) :
    ∃ a : VSpace F m, g = MulAut.conj (τ F m a) (tElem F m) := by
  have hright_sq : g.right * g.right = 1 := congrArg SemidirectProduct.right hg2
  obtain ⟨⟨b, s⟩, hs⟩ := (hAutMulEquiv F m h2).symm.surjective g.right
  have hgr : g.right.1 = hAutPairHom F m (b, s) := congrArg Subtype.val hs.symm
  have hb0 : Multiplicative.toAdd b = 0 := by
    have hpair_sq := congrArg (hAutMulEquiv F m h2) hright_sq
    rw [map_mul, map_one, ← hs, MulEquiv.apply_symm_apply] at hpair_sq
    have hb_sq := congrArg Prod.fst hpair_sq
    simp only [Prod.fst_mul, Prod.fst_one] at hb_sq
    have hb2 : 2 • Multiplicative.toAdd b = 0 := by
      rw [two_nsmul]
      simpa using congrArg Multiplicative.toAdd hb_sq
    ext j
    have hj : (2 : F) * (Multiplicative.toAdd b) j = 0 := by
      simpa [two_nsmul, two_mul] using congrArg (fun x : XSpace F m ↦ x j) hb2
    exact (mul_eq_zero.mp hj).resolve_left h2
  have hs1 : Multiplicative.toAdd s = 1 := by
    rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd s) with hs0 | hs1
    · exfalso
      have hright1 : g.right = 1 := by
        apply Subtype.ext
        rw [hgr]
        simp [hAutPairHom, zmodTwoPowHom, hs0, hb0]
      have hleft_sq := congrArg (fun x : ShearAffineGroup F m ↦ Multiplicative.toAdd x.left) hg2
      change Multiplicative.toAdd (g.left * g.right.1 g.left) = 0 at hleft_sq
      rw [hright1] at hleft_sq
      simp only [Subgroup.coe_one, MulAut.one_apply, toAdd_mul] at hleft_sq
      have hleft1 : g.left = 1 := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_one]
        ext j
        · have h1 : (2 : F) * (Multiplicative.toAdd g.left).1 j = 0 := by
            rw [← one_add_one_eq_two, add_mul, one_mul]
            exact congrArg (fun v : VSpace F m ↦ v.1 j) hleft_sq
          exact (mul_eq_zero.mp h1).resolve_left h2
        · have h1 : (2 : F) * (Multiplicative.toAdd g.left).2 = 0 := by
            rw [← one_add_one_eq_two, add_mul, one_mul]
            exact congrArg (fun v : VSpace F m ↦ v.2) hleft_sq
          exact (mul_eq_zero.mp h1).resolve_left h2
      exact hg1 (SemidirectProduct.ext hleft1 hright1)
    · exact hs1
  have hright_inv : g.right = (tElem F m).right := by
    apply Subtype.ext
    rw [hgr]
    have h1 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
    simp [hAutPairHom, zmodTwoPowHom, hs1, hb0, h1, tElem]
  let v := Multiplicative.toAdd g.left
  refine ⟨((2 : F)⁻¹ • v.1, (2 : F)⁻¹ * v.2), SemidirectProduct.ext ?_ ?_⟩
  · apply Multiplicative.toAdd.injective
    simp only [MulAut.conj_apply, inv_τ, SemidirectProduct.mul_left, left_τ, right_τ,
      tElem, SemidirectProduct.left_inr, map_one, mul_one, toAdd_mul]
    change v = ((2 : F)⁻¹ • v.1, (2 : F)⁻¹ * v.2) +
      Multiplicative.toAdd (invAut F m (Multiplicative.ofAdd (-((2 : F)⁻¹ • v.1, (2 : F)⁻¹ * v.2))))
    rw [invAut_apply, neg_neg]
    refine Prod.ext (funext fun j ↦ ?_) ?_
    · change v.1 j = (2 : F)⁻¹ * v.1 j + (2 : F)⁻¹ * v.1 j
      rw [← two_mul, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
    · change v.2 = (2 : F)⁻¹ * v.2 + (2 : F)⁻¹ * v.2
      rw [← two_mul, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  · simp [MulAut.conj_apply, hright_inv, tElem]

private lemma normalizer_TSub_eq_HSub (F : Type*) [Field F] (m : ℕ) (h2 : (2 : F) ≠ 0) :
    Subgroup.normalizer ((TSub F m : Subgroup (ShearAffineGroup F m)) :
      Set (ShearAffineGroup F m)) = HSub F m := by
  have ht1 : tElem F m ≠ 1 := fun h ↦
    invAut_ne_one m h2 (congrArg (fun x : ShearAffineGroup F m ↦ x.right.1) h)
  have ht2 : tElem F m * tElem F m = 1 := tElem_mul_tElem m
  ext g
  rw [Subgroup.mem_normalizer_iff, mem_HSub_iff]
  constructor
  · intro hg
    have hmem : g * tElem F m * g⁻¹ ∈ TSub F m := (hg (tElem F m)).mp (Subgroup.mem_zpowers _)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hdiv : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
    have htsq : (tElem F m) ^ (2 : ℤ) = 1 := by
      rw [← Int.ofNat_two, zpow_natCast, sq, ht2]
    have hpow : (tElem F m) ^ k = (tElem F m) ^ (k % 2) := by
      conv_lhs => rw [hdiv, zpow_add, zpow_mul, htsq, one_zpow, one_mul]
    rw [hpow] at hk
    have hcomm : g * tElem F m * g⁻¹ = tElem F m := by
      rcases Int.emod_two_eq_zero_or_one k with h0 | h1
      · exfalso
        rw [h0, zpow_zero] at hk
        exact ht1 (by
          calc tElem F m = g⁻¹ * (g * tElem F m * g⁻¹) * g := by group
            _ = g⁻¹ * 1 * g := by rw [← hk]
            _ = 1 := by group)
      · rw [h1, zpow_one] at hk
        exact hk.symm
    have hleft := congrArg (fun x : ShearAffineGroup F m ↦ Multiplicative.toAdd x.left)
      (eq_mul_of_mul_inv_eq hcomm)
    change Multiplicative.toAdd (g.left * g.right.1 1) =
      Multiplicative.toAdd (1 * invAut F m g.left) at hleft
    simp only [map_one, mul_one, one_mul] at hleft
    have hneg : Multiplicative.toAdd g.left = -Multiplicative.toAdd g.left := by
      simpa [invAut] using hleft
    apply Multiplicative.toAdd.injective
    rw [toAdd_one]
    ext j
    · have h1 : (2 : F) * (Multiplicative.toAdd g.left).1 j = 0 := by
        rw [← one_add_one_eq_two, add_mul, one_mul]
        exact eq_neg_iff_add_eq_zero.mp (congrArg (fun v : VSpace F m ↦ v.1 j) hneg)
      exact (mul_eq_zero.mp h1).resolve_left h2
    · have h1 : (2 : F) * (Multiplicative.toAdd g.left).2 = 0 := by
        rw [← one_add_one_eq_two, add_mul, one_mul]
        exact eq_neg_iff_add_eq_zero.mp (congrArg (fun v : VSpace F m ↦ v.2) hneg)
      exact (mul_eq_zero.mp h1).resolve_left h2
  · intro hg h
    have hcomm : g * tElem F m = tElem F m * g := by
      have hcomm_r : Commute g.right (tElem F m).right :=
        (isMulCommutative_HAut F m h2).1.comm _ _
      refine SemidirectProduct.ext ?_ hcomm_r.eq
      simp [hg, tElem]
    have hconj : g * tElem F m * g⁻¹ = tElem F m := mul_inv_eq_of_eq_mul hcomm
    have hconj' : g⁻¹ * tElem F m * g = tElem F m := by
      calc g⁻¹ * tElem F m * g = g⁻¹ * (tElem F m * g) := by group
        _ = g⁻¹ * (g * tElem F m) := by rw [hcomm]
        _ = tElem F m := by group
    constructor
    · intro hmem
      obtain ⟨k, rfl⟩ :=
        Subgroup.mem_zpowers_iff.mp (show h ∈ Subgroup.zpowers (tElem F m) from hmem)
      have hpow : g * (tElem F m) ^ k * g⁻¹ = (tElem F m) ^ k := by
        rw [← conj_zpow, hconj]
      rw [hpow]
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
    · intro hmem
      obtain ⟨k, hk⟩ :=
        Subgroup.mem_zpowers_iff.mp (show g * h * g⁻¹ ∈ Subgroup.zpowers (tElem F m) from hmem)
      have hpow' : g⁻¹ * (tElem F m) ^ k * g = (tElem F m) ^ k := by
        have h1 : (g⁻¹ * tElem F m * (g⁻¹)⁻¹) ^ k = g⁻¹ * (tElem F m) ^ k * (g⁻¹)⁻¹ := conj_zpow
        simp only [inv_inv] at h1
        rw [← h1, hconj']
      have hyk : h = tElem F m ^ k := by
        calc h = g⁻¹ * (g * h * g⁻¹) * g := by group
          _ = g⁻¹ * (tElem F m ^ k) * g := by rw [← hk]
          _ = tElem F m ^ k := hpow'
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, hyk.symm⟩

private lemma normalizer_conj_smul {G : Type*} [Group G] (g : G) (T : Subgroup G) :
    Subgroup.normalizer ((MulAut.conj g • T : Subgroup G) : Set G) =
      MulAut.conj g • Subgroup.normalizer (T : Set G) := by
  ext x
  rw [Subgroup.mem_normalizer_iff, mem_conj_smul_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro hx h
    have h1 := hx (g * h * g⁻¹)
    rw [mem_conj_smul_iff, mem_conj_smul_iff] at h1
    have hl : g⁻¹ * (g * h * g⁻¹) * g = h := by group
    have hr : g⁻¹ * (x * (g * h * g⁻¹) * x⁻¹) * g =
        (g⁻¹ * x * g) * h * (g⁻¹ * x * g)⁻¹ := by group
    rw [hl, hr] at h1
    exact h1
  · intro hx h
    rw [mem_conj_smul_iff, mem_conj_smul_iff]
    have h1 := hx (g⁻¹ * h * g)
    have hr : (g⁻¹ * x * g) * (g⁻¹ * h * g) * (g⁻¹ * x * g)⁻¹ =
        g⁻¹ * (x * h * x⁻¹) * g := by group
    rw [hr] at h1
    exact h1

/-- For any finite field $F$ with $2 \ne 0$ and any $m \in \mathbb{N}$, let $q = |F|$ and
$G = \text{`ShearAffineGroup F m`}$:
1. $G$ is metabelian of order $2q^{2m+1}$;
2. $Z_\infty(G) = \bot$;
3. A subgroup $D \le G$ is a system normalizer of $G$ if and only if $D$ is a conjugate of
   `HSub F m`, equivalently $D = \tau_{\mathbf{a}} H \tau_{\mathbf{a}}^{-1}$ for some
   $\mathbf{a} \in \mathsf{V}$;
4. $G$ has exactly $q^{m+1}$ system normalizers. -/
theorem lem_affine (F : Type*) [Field F] [Finite F] (m : ℕ) (h2 : (2 : F) ≠ 0) :
    Group.IsMetabelian (ShearAffineGroup F m) ∧
    Nat.card (ShearAffineGroup F m) = 2 * (Nat.card F) ^ (2 * m + 1) ∧
    Subgroup.hypercenter (ShearAffineGroup F m) = ⊥ ∧
    (∀ D : Subgroup (ShearAffineGroup F m),
      D.IsSystemNormalizer ↔ ∃ a : VSpace F m, D = MulAut.conj (τ F m a) • HSub F m) ∧
    (∀ D : Subgroup (ShearAffineGroup F m),
      D.IsSystemNormalizer ↔ ∃ g : ShearAffineGroup F m, D = MulAut.conj g • HSub F m) ∧
    Nat.card { D : Subgroup (ShearAffineGroup F m) // D.IsSystemNormalizer } =
      (Nat.card F) ^ (m + 1) := by
  classical
  have hmet : Group.IsMetabelian (ShearAffineGroup F m) := isMetabelian_shearAffineGroup F m h2
  have hcardG : Nat.card (ShearAffineGroup F m) = 2 * (Nat.card F) ^ (2 * m + 1) :=
    card_shearAffineGroup F m h2
  have hhyper : Subgroup.hypercenter (ShearAffineGroup F m) = ⊥ :=
    hypercenter_shearAffineGroup_eq_bot F m h2
  have _ : (PSub F m).Normal := normal_PSub F m h2
  have _ : Finite (ShearAffineGroup F m) :=
    Finite.of_equiv _ (semidirectProductEquivProd (actionHom F m)).symm
  let _ := Fintype.ofFinite F
  let p := ringChar F
  obtain ⟨f, hp, hFq⟩ := FiniteField.card F p
  have hFq_nat : Nat.card F = p ^ (f : ℕ) := (Nat.card_eq_fintype_card).trans hFq
  have hp2 : p ≠ 2 := by
    intro hp_eq
    have hchar2 : CharP F 2 := hp_eq ▸ inferInstance
    have h2zero : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
    exact h2 h2zero
  let r := (f : ℕ) * (2 * m + 1)
  have hr : 1 ≤ r := Nat.mul_pos f.pos (Nat.succ_pos (2 * m))
  have hcardG_pr : Nat.card (ShearAffineGroup F m) = 2 * p ^ r := by
    rw [hcardG, hFq_nat, ← pow_mul]
  have hcardP_pr : Nat.card (PSub F m) = p ^ r := by
    rw [card_PSub, hFq_nat, ← pow_mul]
  have ht1 : tElem F m ≠ 1 := fun h ↦
    invAut_ne_one m h2 (congrArg (fun x : ShearAffineGroup F m ↦ x.right.1) h)
  have ht2 : tElem F m * tElem F m = 1 := tElem_mul_tElem m
  have hTSub_card : Nat.card (TSub F m) = 2 := by
    have hset : (TSub F m : Set (ShearAffineGroup F m)) = {1, tElem F m} := by
      ext y
      simp only [TSub, SetLike.mem_coe, Subgroup.mem_zpowers_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, rfl⟩
        have htsq : (tElem F m) ^ (2 : ℤ) = 1 := by
          rw [← Int.ofNat_two, zpow_natCast, sq, ht2]
        have hdiv : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
        have hpow : (tElem F m) ^ k = (tElem F m) ^ (k % 2) := by
          conv_lhs => rw [hdiv, zpow_add, zpow_mul, htsq, one_zpow, one_mul]
        rw [hpow]
        rcases Int.emod_two_eq_zero_or_one k with h0 | h1
        · exact Or.inl (by simp [h0])
        · exact Or.inr (by simp [h1])
      · rintro (hy1 | hy2)
        · rw [hy1]; exact ⟨0, zpow_zero _⟩
        · rw [hy2]; exact ⟨1, zpow_one _⟩
    have hmem : ∀ y, y ∈ TSub F m ↔ y = 1 ∨ y = tElem F m := fun y ↦ by
      have := Set.ext_iff.mp hset y
      simpa [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff] using this
    let e : TSub F m ≃ Bool :=
      { toFun := fun y ↦ if y.1 = 1 then false else true
        invFun := fun b ↦ match b with
          | false => 1
          | true => ⟨tElem F m, Subgroup.mem_zpowers _⟩
        left_inv := by
          rintro ⟨y, hy⟩
          rcases (hmem y).mp hy with rfl | rfl
          · exact Subtype.ext (by simp)
          · exact Subtype.ext (by simp [ht1])
        right_inv := by
          rintro (false | true)
          · simp
          · simp [ht1] }
    exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans Fintype.card_bool)
  have hsys_τ : ∀ D : Subgroup (ShearAffineGroup F m),
      D.IsSystemNormalizer ↔ ∃ a : VSpace F m, D = MulAut.conj (τ F m a) • HSub F m := by
    intro D
    rw [systemNormalizer_iff_of_card_eq_two_mul_prime_pow hp hp2 hr hcardG_pr hcardP_pr]
    constructor
    · rintro ⟨T, hTcard, rfl⟩
      have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have _ : IsCyclic T := isCyclic_of_prime_card hTcard
      obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := T)
      have hu1 : (u : ShearAffineGroup F m) ≠ 1 := by
        intro h
        have hu_eq : u = 1 := Subtype.ext h
        have hsub : Subsingleton T := ⟨fun a b ↦ by
          obtain ⟨ka, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hu a)
          obtain ⟨kb, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hu b)
          simp [hu_eq]⟩
        have hc : Nat.card T = 1 := Nat.card_unique
        omega
      have hfinT : Finite T := Nat.finite_of_card_ne_zero (by omega)
      let _ := Fintype.ofFinite T
      have hcardT : Fintype.card T = 2 := by rw [← Nat.card_eq_fintype_card, hTcard]
      have hu2 : (u : ShearAffineGroup F m) * (u : ShearAffineGroup F m) = 1 := by
        have := congrArg Subtype.val (by simpa [hcardT] using pow_card_eq_one (x := u))
        simpa [sq] using this
      obtain ⟨a, ha⟩ := eq_conj_τ_tElem_of_sq_eq_one h2 hu1 hu2
      have hTeq : T = MulAut.conj (τ F m a) • TSub F m := by
        ext y
        rw [mem_conj_smul_iff]
        constructor
        · intro hy
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hu ⟨y, hy⟩)
          have hyk : y = (u : ShearAffineGroup F m) ^ k := (congrArg Subtype.val hk).symm
          rw [hyk, ha, MulAut.conj_apply, conj_zpow]
          have hconj : (τ F m a)⁻¹ * (τ F m a * tElem F m ^ k * (τ F m a)⁻¹) * τ F m a =
              tElem F m ^ k := by group
          rw [hconj]
          exact Subgroup.zpow_mem (TSub F m) (Subgroup.mem_zpowers _) k
        · rintro ⟨k, hk⟩
          have hyk : y = τ F m a * (tElem F m ^ k) * (τ F m a)⁻¹ := by
            calc y = τ F m a * ((τ F m a)⁻¹ * y * τ F m a) * (τ F m a)⁻¹ := by group
              _ = τ F m a * (tElem F m ^ k) * (τ F m a)⁻¹ := by rw [← hk]
          have hau : (MulAut.conj (τ F m a)) (tElem F m) = u := ha.symm
          rw [hyk, ← conj_zpow, ← MulAut.conj_apply, hau]
          exact T.zpow_mem u.2 k
      refine ⟨a, ?_⟩
      rw [hTeq, normalizer_conj_smul, normalizer_TSub_eq_HSub F m h2]
    · rintro ⟨a, rfl⟩
      refine ⟨MulAut.conj (τ F m a) • TSub F m, ?_, ?_⟩
      · exact (Nat.card_congr
          ((MulAut.conj (τ F m a)).subgroupMap (TSub F m)).symm.toEquiv).trans hTSub_card
      · rw [normalizer_conj_smul, normalizer_TSub_eq_HSub F m h2]
  have hsys_conj : ∀ D : Subgroup (ShearAffineGroup F m),
      D.IsSystemNormalizer ↔ ∃ g : ShearAffineGroup F m, D = MulAut.conj g • HSub F m := by
    intro D
    rw [hsys_τ]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨τ F m a, rfl⟩
    · rintro ⟨g, rfl⟩
      let r : ShearAffineGroup F m := SemidirectProduct.inr g.right
      have hg_eq : g = τ F m (Multiplicative.toAdd g.left) * r :=
        SemidirectProduct.ext (by simp [τ, r]) (by simp [τ, r])
      have hinr_H : MulAut.conj r • HSub F m = HSub F m := by
        ext x
        rw [mem_conj_smul_iff, mem_HSub_iff, mem_HSub_iff, ← map_inv]
        simp only [r, SemidirectProduct.mul_left, SemidirectProduct.left_inr,
          SemidirectProduct.right_inr, one_mul]
        constructor
        · intro h
          have h1 := congrArg (g.right : MulAut (Multiplicative (VSpace F m))) h
          simpa [map_one] using h1
        · intro h
          simp [h]
      have hleft_eq : (τ F m (Multiplicative.toAdd g.left) * r).left = g.left := by
        simp [τ, r]
      refine ⟨Multiplicative.toAdd g.left, ?_⟩
      rw [hg_eq, hleft_eq, map_mul, mul_smul, hinr_H]
  have hcard_sys : Nat.card { D : Subgroup (ShearAffineGroup F m) // D.IsSystemNormalizer } =
      (Nat.card F) ^ (m + 1) := by
    let φ : VSpace F m → { D : Subgroup (ShearAffineGroup F m) // D.IsSystemNormalizer } :=
      fun a ↦ ⟨MulAut.conj (τ F m a) • HSub F m, (hsys_τ _).mpr ⟨a, rfl⟩⟩
    have hbij : Function.Bijective φ := by
      refine ⟨fun a₁ a₂ h ↦ (conj_τ_HSub_inj h2).mp (congrArg Subtype.val h), ?_⟩
      rintro ⟨D, hD⟩
      obtain ⟨a, ha⟩ := (hsys_τ D).mp hD
      exact ⟨a, Subtype.ext ha.symm⟩
    rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_prod, Nat.card_fun, Nat.card_fin,
      pow_succ]
  exact ⟨hmet, hcardG, hhyper, hsys_τ, hsys_conj, hcard_sys⟩

/-- Canonical finite field $\mathbb{F}_q$ constructed as `GaloisField p f` for any prime power
$q = p^f$ (`IsPrimePow q`). -/
abbrev PrimePowField (q : ℕ) (hq : IsPrimePow q) : Type :=
  let _ : Fact q.minFac.Prime := ⟨Nat.minFac_prime hq.ne_one⟩
  GaloisField q.minFac (q.factorization q.minFac)

/-- The cardinality of `PrimePowField q hq` is `q`. -/
theorem card_primePowField {q : ℕ} (hq : IsPrimePow q) :
    Nat.card (PrimePowField q hq) = q := by
  obtain ⟨k, _, hk_pos, hq_eq⟩ := (isPrimePow_nat_iff_bounded_log_minFac q).mp hq
  have hp : q.minFac.Prime := Nat.minFac_prime hq.ne_one
  have _ : Fact q.minFac.Prime := ⟨hp⟩
  have hfac : q.factorization q.minFac = k := by
    have h1 : q.factorization = Finsupp.single q.minFac k :=
      (congrArg Nat.factorization hq_eq).trans (hp.factorization_pow (k := k))
    rw [h1, Finsupp.single_eq_same]
  have hcard := GaloisField.card q.minFac (q.factorization q.minFac) (hfac ▸ hk_pos.ne')
  rw [hcard, hfac, ← hq_eq]

/-- In `PrimePowField q hq`, `2 ≠ 0` whenever `q` is odd. -/
theorem two_ne_zero_primePowField {q : ℕ} (hq : IsPrimePow q) (hodd : Odd q) :
    (2 : PrimePowField q hq) ≠ 0 := by
  have hp : q.minFac.Prime := Nat.minFac_prime hq.ne_one
  have hp2 : q.minFac ≠ 2 := by
    intro h2
    have hdvd : 2 ∣ q := h2 ▸ Nat.minFac_dvd q
    obtain ⟨m, hm⟩ := hdvd
    have hmod : q % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  have _ : Fact q.minFac.Prime := ⟨hp⟩
  intro hzero
  have h2cast : ((2 : ℕ) : PrimePowField q hq) = 0 := by simpa using hzero
  have hdvd : q.minFac ∣ 2 :=
    (CharP.cast_eq_zero_iff (PrimePowField q hq) q.minFac 2).mp h2cast
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)

/-- Affine shear group `ShearAffineGroup (PrimePowField q hq) m` over the finite field of order
$q$ and dimension $m$. -/
abbrev PaperGroup (q m : ℕ) (hq : IsPrimePow q) : Type :=
  ShearAffineGroup (PrimePowField q hq) m

/-- For every odd prime power $q$ and any $m \in \mathbb{N}$, `PaperGroup q m hq` is metabelian of
order $2q^{2m+1}$ with trivial hypercenter, system normalizers given precisely by the conjugates
$\tau_{\mathbf{a}} H \tau_{\mathbf{a}}^{-1}$, and exactly $q^{m+1}$ system normalizers. -/
theorem lem_affine_primePow {q m : ℕ} (hq : IsPrimePow q) (hodd : Odd q) :
    Group.IsMetabelian (PaperGroup q m hq) ∧
    Nat.card (PaperGroup q m hq) = 2 * q ^ (2 * m + 1) ∧
    Subgroup.hypercenter (PaperGroup q m hq) = ⊥ ∧
    (∀ D : Subgroup (PaperGroup q m hq),
      D.IsSystemNormalizer ↔
        ∃ a : VSpace (PrimePowField q hq) m,
          D = MulAut.conj (τ (PrimePowField q hq) m a) •
            HSub (PrimePowField q hq) m) ∧
    Nat.card { D : Subgroup (PaperGroup q m hq) // D.IsSystemNormalizer } = q ^ (m + 1) := by
  have h2 := two_ne_zero_primePowField hq hodd
  have hcardF := card_primePowField hq
  obtain ⟨h1, h2', h3, h4, _, h6⟩ := lem_affine (PrimePowField q hq) m h2
  rw [hcardF] at h2' h6
  exact ⟨h1, h2', h3, h4, h6⟩

end AffineLemma

end Papers.arxiv_2609_22764
