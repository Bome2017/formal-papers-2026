module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahram Khazaei, "Separating Abelian and
   Homomorphic Entropy Cones", arXiv:2608.09543 (v1), https://arxiv.org/abs/2608.09543v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Witness Group and Sixteen Normal Subgroups

This module constructs the class-two 2-group `GHat` of order `2^44`, its quotient `WitnessG`
of order `2^43`, the explicit binary coordinate model `GCoord`, the relation-graph vertices
and edge differences, and the eight preliminary and sixteen witness normal subgroups from
Section 4 of Shahram Khazaei, *Separating Abelian and Homomorphic Entropy Cones*
(`arXiv:2608.09543v1`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_09543

open scoped Pointwise commutatorElement

/-! ## Binary Coordinate Spaces and the Group `GHat` -/

/-- The 8-dimensional binary vector space `F_2^8`. -/
abbrev V8 := Fin 8 → ZMod 2

/-- Index pairs `(i, j)` with `i < j` in `Fin 8`, indexing commutator basis vectors. -/
abbrev CommPair := {p : Fin 8 × Fin 8 // p.1 < p.2}

/-- The 36-dimensional binary central space spanned by `s_i` (`8`) and `c_{ij}` (`28`). -/
abbrev C36 := (Fin 8 → ZMod 2) × (CommPair → ZMod 2)

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 :=
  (by decide : ∀ x : ZMod 2, x + x = 0) a

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a

private lemma zmod2_two_eq_zero : (2 : ZMod 2) = 0 := by decide
private lemma zmod2_four_eq_zero : (4 : ZMod 2) = 0 := by decide

private lemma prod_fst_sum {α β ι : Type*} [AddCommMonoid α] [AddCommMonoid β]
    (s : Finset ι) (f : ι → α × β) : (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 :=
  map_sum (AddMonoidHom.fst α β) f s

private lemma prod_snd_sum {α β ι : Type*} [AddCommMonoid α] [AddCommMonoid β]
    (s : Finset ι) (f : ι → α × β) : (∑ i ∈ s, f i).2 = ∑ i ∈ s, (f i).2 :=
  map_sum (AddMonoidHom.snd α β) f s

private lemma single_pair_self (i : Fin 8) (k : CommPair) :
    (Pi.single (M := fun _ ↦ ZMod 2) i 1 k.1.2) *
      (Pi.single (M := fun _ ↦ ZMod 2) i 1 k.1.1) = 0 := by
  by_cases h1 : k.1.2 = i
  · have h2 : k.1.1 ≠ i := fun h ↦ k.2.ne (h.trans h1.symm)
    simp [h1, h2]
  · simp [h1]

private lemma single_pair_lt {i j : Fin 8} (hij : i < j) (k : CommPair) :
    (Pi.single (M := fun _ ↦ ZMod 2) i 1 k.1.2) *
      (Pi.single (M := fun _ ↦ ZMod 2) j 1 k.1.1) = 0 := by
  by_cases h1 : k.1.2 = i
  · have h2 : k.1.1 ≠ j := fun h ↦ Nat.not_lt_of_gt hij (Fin.lt_def.mp (h ▸ h1 ▸ k.2))
    simp [h1, h2]
  · simp [h1]

private lemma single_pair_mul {i j : Fin 8} (hij : i < j) (k : CommPair) :
    (Pi.single (M := fun _ ↦ ZMod 2) j 1 k.1.2) *
      (Pi.single (M := fun _ ↦ ZMod 2) i 1 k.1.1) =
      Pi.single (M := fun _ ↦ ZMod 2) (⟨(i, j), hij⟩ : CommPair) 1 k := by
  by_cases h1 : k.1.1 = i <;> by_cases h2 : k.1.2 = j
  · have hp : k = ⟨(i, j), hij⟩ := Subtype.ext (Prod.ext h1 h2)
    simp [hp]
  · have hp : k ≠ ⟨(i, j), hij⟩ := fun h ↦ h2 (congrArg (fun p : CommPair ↦ p.1.2) h)
    simp [h2, hp]
  · have hp : k ≠ ⟨(i, j), hij⟩ := fun h ↦ h1 (congrArg (fun p : CommPair ↦ p.1.1) h)
    simp [h1, hp]
  · have hp : k ≠ ⟨(i, j), hij⟩ := fun h ↦ h1 (congrArg (fun p : CommPair ↦ p.1.1) h)
    simp [h1, hp]

theorem card_commPair : Fintype.card CommPair = 28 := by decide
theorem card_v8 : Fintype.card V8 = 2 ^ 8 := by rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
theorem finrank_v8 : Module.finrank (ZMod 2) V8 = 8 := by rw [Module.finrank_pi, Fintype.card_fin]
theorem finrank_c36 : Module.finrank (ZMod 2) C36 = 36 := by
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, card_commPair]

/-- Basis vector `s_i` in `C36` corresponding to `g_i^2`. -/
def sBasis36 (i : Fin 8) : C36 := (Pi.single i 1, 0)
theorem sBasis36_def (i : Fin 8) : sBasis36 i = (Pi.single i 1, 0) := by rfl
@[simp] theorem sBasis36_fst (i : Fin 8) : (sBasis36 i).1 = Pi.single i 1 := by rfl
@[simp] theorem sBasis36_snd (i : Fin 8) : (sBasis36 i).2 = 0 := by rfl

/-- Basis vector `c_{ij}` in `C36` (`i < j`) corresponding to `[g_i, g_j]`. -/
def cBasis36 (i j : Fin 8) (hij : i < j) : C36 := (0, Pi.single ⟨(i, j), hij⟩ 1)
theorem cBasis36_def (i j : Fin 8) (hij : i < j) :
    cBasis36 i j hij = (0, Pi.single ⟨(i, j), hij⟩ 1) := by rfl
@[simp] theorem cBasis36_fst (i j : Fin 8) (hij : i < j) : (cBasis36 i j hij).1 = 0 := by rfl
@[simp] theorem cBasis36_snd (i j : Fin 8) (hij : i < j) :
    (cBasis36 i j hij).2 = Pi.single ⟨(i, j), hij⟩ 1 := by rfl

private def cocycleFun36 (u v : V8) : C36 :=
  (∑ i : Fin 8, (u i * v i) • sBasis36 i) +
    (∑ p : CommPair, (u p.1.2 * v p.1.1) • cBasis36 p.1.1 p.1.2 p.2)

private lemma cocycleFun36_fst (u v : V8) (i : Fin 8) : (cocycleFun36 u v).1 i = u i * v i := by
  rw [cocycleFun36, Prod.fst_add, prod_fst_sum, prod_fst_sum, Pi.add_apply, Finset.sum_apply,
    Finset.sum_apply]
  have hz : (∑ p : CommPair, ((u p.1.2 * v p.1.1) • cBasis36 p.1.1 p.1.2 p.2).1 i) = 0 := by simp
  rw [hz, add_zero, Finset.sum_eq_single i]
  · simp
  · intro b _ hbi; simp [hbi]
  · simp

private lemma cocycleFun36_snd (u v : V8) (p : CommPair) :
    (cocycleFun36 u v).2 p = u p.1.2 * v p.1.1 := by
  rw [cocycleFun36, Prod.snd_add, prod_snd_sum, prod_snd_sum, Pi.add_apply, Finset.sum_apply,
    Finset.sum_apply]
  have hz : (∑ i : Fin 8, ((u i * v i) • sBasis36 i).2 p) = 0 := by simp
  rw [hz, zero_add, Finset.sum_eq_single p]
  · simp
  · intro q _ hqp; simp [show (⟨(q.1.1, q.1.2), q.2⟩ : CommPair) ≠ p from by simpa using hqp]
  · simp

/-- The bilinear 2-cocycle `f : V8 × V8 → C36`. -/
def cocycleF36 : V8 →ₗ[ZMod 2] V8 →ₗ[ZMod 2] C36 where
  toFun u :=
    { toFun := fun v ↦ cocycleFun36 u v
      map_add' := fun v₁ v₂ ↦ Prod.ext
        (funext fun i ↦ by simp [cocycleFun36_fst, mul_add])
        (funext fun p ↦ by simp [cocycleFun36_snd, mul_add])
      map_smul' := fun r v ↦ Prod.ext
        (funext fun i ↦ by simp [cocycleFun36_fst, smul_eq_mul]; ring)
        (funext fun p ↦ by simp [cocycleFun36_snd, smul_eq_mul]; ring) }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ Prod.ext
    (funext fun i ↦ by simp [cocycleFun36_fst, add_mul])
    (funext fun p ↦ by simp [cocycleFun36_snd, add_mul])
  map_smul' r u := LinearMap.ext fun v ↦ Prod.ext
    (funext fun i ↦ by simp [cocycleFun36_fst, smul_eq_mul]; ring)
    (funext fun p ↦ by simp [cocycleFun36_snd, smul_eq_mul]; ring)

theorem cocycleF36_apply (u v : V8) :
    cocycleF36 u v =
      (∑ i : Fin 8, (u i * v i) • sBasis36 i) +
        (∑ p : CommPair, (u p.1.2 * v p.1.1) • cBasis36 p.1.1 p.1.2 p.2) := by rfl
@[simp] theorem cocycleF36_fst_apply (u v : V8) (i : Fin 8) :
    (cocycleF36 u v).1 i = u i * v i := cocycleFun36_fst u v i
@[simp] theorem cocycleF36_snd_apply (u v : V8) (p : CommPair) :
    (cocycleF36 u v).2 p = u p.1.2 * v p.1.1 := cocycleFun36_snd u v p

/-- The pre-quotient class-two 2-group `GHat` of order `2^44`. -/
@[ext]
structure GHat where
  /-- Binary vector-space coordinate in `V8`. -/
  u : V8
  /-- Central coordinate in `C36`. -/
  c : C36
  deriving DecidableEq

instance instFintypeGHat : Fintype GHat :=
  Fintype.ofEquiv (V8 × C36)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun x ↦ (x.u, x.c), fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

instance instGroupGHat : Group GHat where
  one := ⟨0, 0⟩
  mul x y := ⟨x.u + y.u, x.c + y.c + cocycleF36 x.u y.u⟩
  inv x := ⟨x.u, x.c + cocycleF36 x.u x.u⟩
  mul_assoc x y z := by
    change GHat.mk (x.u + y.u + z.u)
        (x.c + y.c + cocycleF36 x.u y.u + z.c + cocycleF36 (x.u + y.u) z.u) =
      GHat.mk (x.u + (y.u + z.u))
        (x.c + (y.c + z.c + cocycleF36 y.u z.u) + cocycleF36 x.u (y.u + z.u))
    apply GHat.ext
    · funext i; exact add_assoc (x.u i) (y.u i) (z.u i)
    · apply Prod.ext <;> funext i <;>
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, LinearMap.add_apply] <;>
        ring
  one_mul x := by change GHat.mk (0 + x.u) (0 + x.c + cocycleF36 0 x.u) = x; ext i <;> simp
  mul_one x := by change GHat.mk (x.u + 0) (x.c + 0 + cocycleF36 x.u 0) = x; ext i <;> simp
  inv_mul_cancel x := by
    change GHat.mk (x.u + x.u) (x.c + cocycleF36 x.u x.u + x.c + cocycleF36 x.u x.u) =
      GHat.mk 0 0
    apply GHat.ext
    · funext i; exact zmod2_add_self (x.u i)
    · apply Prod.ext <;> funext i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      · rw [add_right_comm (x.c.1 i) _ (x.c.1 i), zmod2_add_self, zero_add, zmod2_add_self]; rfl
      · rw [add_right_comm (x.c.2 i) _ (x.c.2 i), zmod2_add_self, zero_add, zmod2_add_self]; rfl

@[simp] theorem GHat.one_u : (1 : GHat).u = 0 := by rfl
@[simp] theorem GHat.one_c : (1 : GHat).c = 0 := by rfl
@[simp] theorem GHat.mul_u (x y : GHat) : (x * y).u = x.u + y.u := by rfl
@[simp] theorem GHat.mul_c (x y : GHat) : (x * y).c = x.c + y.c + cocycleF36 x.u y.u := by rfl
@[simp] theorem GHat.inv_u (x : GHat) : (x⁻¹).u = x.u := by rfl
@[simp] theorem GHat.inv_c (x : GHat) : (x⁻¹).c = x.c + cocycleF36 x.u x.u := by rfl

theorem card_gHat : Fintype.card GHat = 2 ^ 44 := by
  have he : GHat ≃ V8 × C36 :=
    ⟨fun x ↦ (x.u, x.c), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Fintype.card_eq_nat_card, Nat.card_congr he, Nat.card_prod, Nat.card_prod,
    Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ZMod.card, Fintype.card_fin, card_commPair, ← pow_add, ← pow_add]

/-- Standard generator `g_{i+1} = (e_{i+1}, 0)` in `GHat` (0-indexed `i : Fin 8`). -/
def gHat (i : Fin 8) : GHat := ⟨Pi.single i 1, 0⟩
theorem gHat_def (i : Fin 8) : gHat i = ⟨Pi.single i 1, 0⟩ := by rfl
@[simp] theorem gHat_u (i : Fin 8) : (gHat i).u = Pi.single i 1 := by rfl
@[simp] theorem gHat_c (i : Fin 8) : (gHat i).c = 0 := by rfl

theorem gHat_sq (i : Fin 8) : gHat i ^ 2 = ⟨0, sBasis36 i⟩ := by
  rw [sq]; ext k
  · simp [zmod2_add_self]
  · simp only [GHat.mul_c, gHat_c, gHat_u, zero_add, cocycleF36_fst_apply, sBasis36_fst]
    by_cases hk : k = i <;> simp [hk]
  · simp only [GHat.mul_c, gHat_c, gHat_u, zero_add, cocycleF36_snd_apply, sBasis36_snd]
    exact single_pair_self i k

theorem gHat_comm (i j : Fin 8) (hij : i < j) :
    (gHat i)⁻¹ * (gHat j)⁻¹ * gHat i * gHat j = ⟨0, cBasis36 i j hij⟩ := by
  ext k
  · simp only [GHat.mul_u, GHat.inv_u, gHat_u, Pi.add_apply, Pi.zero_apply]
    ring_nf; simp [zmod2_two_eq_zero]
  · simp only [GHat.mul_c, GHat.inv_c, gHat_c, gHat_u, GHat.mul_u, GHat.inv_u, Prod.fst_add,
      Pi.zero_apply, Pi.add_apply, cocycleF36_fst_apply, cBasis36_fst]
    ring_nf; simp [zmod2_two_eq_zero, zmod2_four_eq_zero]
  · simp only [GHat.mul_c, GHat.inv_c, gHat_c, gHat_u, GHat.mul_u, GHat.inv_u, Prod.snd_add,
      Prod.snd_zero, Pi.zero_apply, Pi.add_apply, cocycleF36_snd_apply, cBasis36_snd]
    rw [single_pair_self i k, single_pair_self j k, single_pair_lt hij k]
    simp only [add_zero, add_mul]
    rw [single_pair_self i k, single_pair_self j k, single_pair_lt hij k]
    simp only [zero_add, add_zero]
    exact single_pair_mul hij k

theorem gHat_commutator (i j : Fin 8) (hij : i < j) :
    ⁅gHat i, gHat j⁆ = ⟨0, cBasis36 i j hij⟩ := by
  calc
    ⁅gHat i, gHat j⁆ = (gHat i)⁻¹ * (gHat j)⁻¹ * gHat i * gHat j := by
      change gHat i * gHat j * (gHat i)⁻¹ * (gHat j)⁻¹ = _
      ext k
      · simp only [GHat.mul_u, GHat.inv_u, gHat_u, Pi.add_apply]
      · simp only [GHat.mul_c, GHat.inv_c, gHat_c, gHat_u, GHat.mul_u, GHat.inv_u,
          Prod.fst_add, Prod.fst_zero, Pi.zero_apply, Pi.add_apply, cocycleF36_fst_apply]
        ring_nf
      · simp only [GHat.mul_c, GHat.inv_c, gHat_c, gHat_u, GHat.mul_u, GHat.inv_u,
          Prod.snd_add, Prod.snd_zero, Pi.zero_apply, Pi.add_apply, cocycleF36_snd_apply]
        rw [single_pair_lt hij k, single_pair_self i k, single_pair_self j k]
        simp only [zero_add, add_zero, add_mul]
    _ = ⟨0, cBasis36 i j hij⟩ := gHat_comm i j hij

/-! ## Quotient Group `WitnessG` and Coordinate Model `GCoord` -/

/-- The central normal subgroup `⟨g_6^2⟩ = ⟨s_6⟩` in `GHat`. -/
def witnessQuotSubgroup : Subgroup GHat := Subgroup.normalClosure ({gHat 5 ^ 2} : Set GHat)
theorem witnessQuotSubgroup_def :
    witnessQuotSubgroup = Subgroup.normalClosure ({gHat 5 ^ 2} : Set GHat) := by rfl
instance instNormalWitnessQuotSubgroup : witnessQuotSubgroup.Normal := by
  rw [witnessQuotSubgroup_def]; exact Subgroup.normalClosure_normal

/-- The quotient witness group `G = GHat / ⟨g_6^2⟩` of order `2^43`. -/
abbrev WitnessG := GHat ⧸ witnessQuotSubgroup

/-- The 35-dimensional central coordinate space obtained by dropping `s_6`. -/
abbrev C35 := ({i : Fin 8 // i ≠ 5} → ZMod 2) × (CommPair → ZMod 2)

private lemma card_c35_index : Fintype.card {i : Fin 8 // i ≠ 5} = 7 := by decide
theorem finrank_c35 : Module.finrank (ZMod 2) C35 = 35 := by
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, card_c35_index, card_commPair]

/-- Basis vector `s_i` (`i ≠ 5`) in `C35`. -/
def sBasis35 (i : {i : Fin 8 // i ≠ 5}) : C35 := (Pi.single i 1, 0)
theorem sBasis35_def (i : {i : Fin 8 // i ≠ 5}) : sBasis35 i = (Pi.single i 1, 0) := by rfl
@[simp] theorem sBasis35_fst (i : {i : Fin 8 // i ≠ 5}) : (sBasis35 i).1 = Pi.single i 1 := by rfl
@[simp] theorem sBasis35_snd (i : {i : Fin 8 // i ≠ 5}) : (sBasis35 i).2 = 0 := by rfl

/-- Basis vector `c_{ij}` (`i < j`) in `C35`. -/
def cBasis35 (i j : Fin 8) (hij : i < j) : C35 := (0, Pi.single ⟨(i, j), hij⟩ 1)
theorem cBasis35_def (i j : Fin 8) (hij : i < j) :
    cBasis35 i j hij = (0, Pi.single ⟨(i, j), hij⟩ 1) := by rfl
@[simp] theorem cBasis35_fst (i j : Fin 8) (hij : i < j) : (cBasis35 i j hij).1 = 0 := by rfl
@[simp] theorem cBasis35_snd (i j : Fin 8) (hij : i < j) :
    (cBasis35 i j hij).2 = Pi.single ⟨(i, j), hij⟩ 1 := by rfl

/-- Linear projection `C36 → C35` killing `s_6` (index `5`). -/
def projC36To35 : C36 →ₗ[ZMod 2] C35 where
  toFun c := (fun i ↦ c.1 i.1, c.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem projC36To35_apply (c : C36) : projC36To35 c = (fun i ↦ c.1 i.1, c.2) := by rfl
@[simp] theorem projC36To35_fst (c : C36) (i : {i : Fin 8 // i ≠ 5}) :
    (projC36To35 c).1 i = c.1 i.1 := by rfl
@[simp] theorem projC36To35_snd (c : C36) : (projC36To35 c).2 = c.2 := by rfl
@[simp] theorem projC36To35_sBasis36_five : projC36To35 (sBasis36 5) = 0 := by
  ext i <;> simp [i.2]

/-- Induced bilinear 2-cocycle `V8 × V8 → C35` after quotienting by `s_6`. -/
def cocycleF35 : V8 →ₗ[ZMod 2] V8 →ₗ[ZMod 2] C35 where
  toFun u := projC36To35.comp (cocycleF36 u)
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp
theorem cocycleF35_apply (u v : V8) : cocycleF35 u v = projC36To35 (cocycleF36 u v) := by rfl
@[simp] theorem cocycleF35_fst_apply (u v : V8) (i : {i : Fin 8 // i ≠ 5}) :
    (cocycleF35 u v).1 i = u i.1 * v i.1 := by simp [cocycleF35_apply]
@[simp] theorem cocycleF35_snd_apply (u v : V8) (p : CommPair) :
    (cocycleF35 u v).2 p = u p.1.2 * v p.1.1 := by simp [cocycleF35_apply]

/-- Explicit binary coordinate model `GCoord = V8 × C35` of the witness group `G`. -/
@[ext]
structure GCoord where
  /-- Binary vector-space coordinate in `V8`. -/
  u : V8
  /-- Central coordinate in `C35`. -/
  c : C35
  deriving DecidableEq

instance instFintypeGCoord : Fintype GCoord :=
  Fintype.ofEquiv (V8 × C35)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun x ↦ (x.u, x.c), fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

instance instGroupGCoord : Group GCoord where
  one := ⟨0, 0⟩
  mul x y := ⟨x.u + y.u, x.c + y.c + cocycleF35 x.u y.u⟩
  inv x := ⟨x.u, x.c + cocycleF35 x.u x.u⟩
  mul_assoc x y z := by
    change GCoord.mk (x.u + y.u + z.u)
        (x.c + y.c + cocycleF35 x.u y.u + z.c + cocycleF35 (x.u + y.u) z.u) =
      GCoord.mk (x.u + (y.u + z.u))
        (x.c + (y.c + z.c + cocycleF35 y.u z.u) + cocycleF35 x.u (y.u + z.u))
    apply GCoord.ext
    · funext i; exact add_assoc (x.u i) (y.u i) (z.u i)
    · apply Prod.ext <;> funext i <;>
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, LinearMap.add_apply] <;>
        ring
  one_mul x := by change GCoord.mk (0 + x.u) (0 + x.c + cocycleF35 0 x.u) = x; ext i <;> simp
  mul_one x := by change GCoord.mk (x.u + 0) (x.c + 0 + cocycleF35 x.u 0) = x; ext i <;> simp
  inv_mul_cancel x := by
    change GCoord.mk (x.u + x.u) (x.c + cocycleF35 x.u x.u + x.c + cocycleF35 x.u x.u) =
      GCoord.mk 0 0
    apply GCoord.ext
    · funext i; exact zmod2_add_self (x.u i)
    · apply Prod.ext <;> funext i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      · rw [add_right_comm (x.c.1 i) _ (x.c.1 i), zmod2_add_self, zero_add, zmod2_add_self]; rfl
      · rw [add_right_comm (x.c.2 i) _ (x.c.2 i), zmod2_add_self, zero_add, zmod2_add_self]; rfl

@[simp] theorem GCoord.one_u : (1 : GCoord).u = 0 := by rfl
@[simp] theorem GCoord.one_c : (1 : GCoord).c = 0 := by rfl
@[simp] theorem GCoord.mul_u (x y : GCoord) : (x * y).u = x.u + y.u := by rfl
@[simp] theorem GCoord.mul_c (x y : GCoord) :
    (x * y).c = x.c + y.c + cocycleF35 x.u y.u := by rfl
@[simp] theorem GCoord.inv_u (x : GCoord) : (x⁻¹).u = x.u := by rfl
@[simp] theorem GCoord.inv_c (x : GCoord) :
    (x⁻¹).c = x.c + cocycleF35 x.u x.u := by rfl

/-- Surjective quotient homomorphism `GHat →* GCoord`. -/
def projGHatToGCoord : GHat →* GCoord where
  toFun x := ⟨x.u, projC36To35 x.c⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [cocycleF35_apply]
theorem projGHatToGCoord_def (x : GHat) :
    projGHatToGCoord x = ⟨x.u, projC36To35 x.c⟩ := by rfl
@[simp] theorem projGHatToGCoord_u (x : GHat) : (projGHatToGCoord x).u = x.u := by rfl
@[simp] theorem projGHatToGCoord_c (x : GHat) :
    (projGHatToGCoord x).c = projC36To35 x.c := by rfl

private def liftGCoordToGHat (y : GCoord) : GHat :=
  ⟨y.u, (fun i ↦ if h : i = 5 then 0 else y.c.1 ⟨i, h⟩, y.c.2)⟩

private lemma projGHatToGCoord_lift (y : GCoord) :
    projGHatToGCoord (liftGCoordToGHat y) = y := by
  ext i <;> first | rfl | simp [liftGCoordToGHat, i.2]

theorem projGHatToGCoord_surjective : Function.Surjective projGHatToGCoord :=
  fun y ↦ ⟨liftGCoordToGHat y, projGHatToGCoord_lift y⟩

theorem witnessQuotSubgroup_eq_ker : witnessQuotSubgroup = projGHatToGCoord.ker := by
  apply le_antisymm
  · rw [witnessQuotSubgroup_def]
    apply Subgroup.normalClosure_le_normal
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    change projGHatToGCoord (gHat 5 ^ 2) = 1
    rw [gHat_sq]
    ext i <;> simp [projGHatToGCoord_def]
  · intro x hx
    rw [MonoidHom.mem_ker, GCoord.ext_iff] at hx
    rcases hx with ⟨hxu, hxc⟩
    have hxc1 : ∀ i : {i : Fin 8 // i ≠ 5}, x.c.1 i.1 = 0 := fun i ↦ by
      simpa using congrArg (fun p : C35 ↦ p.1 i) hxc
    have hxc2 : x.c.2 = 0 := by simpa using congrArg Prod.snd hxc
    rcases zmod2_eq_zero_or_one (x.c.1 5) with h5 | h5
    · have hxone : x = 1 := by
        ext i
        · exact congrFun hxu i
        · by_cases hi : i = 5
          · subst hi; exact h5
          · exact hxc1 ⟨i, hi⟩
        · exact congrFun hxc2 i
      rw [hxone]; exact witnessQuotSubgroup.one_mem
    · have hxgen : x = gHat 5 ^ 2 := by
        rw [gHat_sq]
        ext i
        · exact congrFun hxu i
        · by_cases hi : i = 5
          · subst hi; simpa using h5
          · simpa [hi] using hxc1 ⟨i, hi⟩
        · simpa using congrFun hxc2 i
      rw [hxgen, witnessQuotSubgroup_def]
      exact Subgroup.subset_normalClosure (Set.mem_singleton (gHat 5 ^ 2))

theorem mem_witnessQuotSubgroup_iff (x : GHat) :
    x ∈ witnessQuotSubgroup ↔ projGHatToGCoord x = 1 := by
  rw [witnessQuotSubgroup_eq_ker, MonoidHom.mem_ker]

noncomputable instance instFintypeWitnessG : Fintype WitnessG := Fintype.ofFinite WitnessG

/-- Canonical isomorphism `WitnessG ≃* GCoord`. -/
noncomputable def witnessGEquivGCoord : WitnessG ≃* GCoord :=
  QuotientGroup.liftEquiv witnessQuotSubgroup projGHatToGCoord_surjective
    witnessQuotSubgroup_eq_ker

@[simp]
theorem witnessGEquivGCoord_mk (x : GHat) :
    witnessGEquivGCoord (QuotientGroup.mk x) = projGHatToGCoord x :=
  QuotientGroup.liftEquiv_mk witnessQuotSubgroup projGHatToGCoord_surjective
    witnessQuotSubgroup_eq_ker x

theorem card_gCoord : Fintype.card GCoord = 2 ^ 43 := by
  have he : GCoord ≃ V8 × C35 :=
    ⟨fun x ↦ (x.u, x.c), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Fintype.card_eq_nat_card, Nat.card_congr he, Nat.card_prod, Nat.card_prod,
    Nat.card_fun, Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ZMod.card, Fintype.card_fin, card_c35_index, card_commPair, ← pow_add, ← pow_add]

theorem card_witnessG : Fintype.card WitnessG = 2 ^ 43 := by
  rw [Fintype.card_congr witnessGEquivGCoord.toEquiv, card_gCoord]

/-- Generator `g_{i+1}` in `WitnessG` (0-indexed `i : Fin 8`). -/
def gWitness (i : Fin 8) : WitnessG := QuotientGroup.mk (gHat i)
theorem gWitness_def (i : Fin 8) : gWitness i = QuotientGroup.mk (gHat i) := by rfl

/-- Generator `g_{i+1}` in `GCoord` (0-indexed `i : Fin 8`). -/
def gCoord (i : Fin 8) : GCoord := ⟨Pi.single i 1, 0⟩
theorem gCoord_def (i : Fin 8) : gCoord i = ⟨Pi.single i 1, 0⟩ := by rfl
@[simp] theorem gCoord_u (i : Fin 8) : (gCoord i).u = Pi.single i 1 := by rfl
@[simp] theorem gCoord_c (i : Fin 8) : (gCoord i).c = 0 := by rfl

@[simp] theorem witnessGEquivGCoord_gWitness (i : Fin 8) :
    witnessGEquivGCoord (gWitness i) = gCoord i := by
  rw [gWitness_def, witnessGEquivGCoord_mk]; ext <;> simp

@[simp] theorem witnessGEquivGCoord_symm_gCoord (i : Fin 8) :
    witnessGEquivGCoord.symm (gCoord i) = gWitness i := by
  apply witnessGEquivGCoord.injective; simp

@[simp] theorem gWitness_five_sq : gWitness 5 ^ 2 = 1 := by
  rw [gWitness_def, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, witnessQuotSubgroup_def]
  exact Subgroup.subset_normalClosure (Set.mem_singleton (gHat 5 ^ 2))

@[simp] theorem gCoord_five_sq : gCoord 5 ^ 2 = 1 := by
  have h := congrArg witnessGEquivGCoord gWitness_five_sq
  simpa only [map_pow, witnessGEquivGCoord_gWitness, map_one] using h

theorem gWitness_five_inv : (gWitness 5)⁻¹ = gWitness 5 :=
  inv_eq_of_mul_eq_one_left (by rw [← sq, gWitness_five_sq])

@[simp] theorem gCoord_five_inv : (gCoord 5)⁻¹ = gCoord 5 :=
  inv_eq_of_mul_eq_one_left (by rw [← sq, gCoord_five_sq])

theorem gCoord_sq (i : Fin 8) (hi : i ≠ 5) : gCoord i ^ 2 = ⟨0, sBasis35 ⟨i, hi⟩⟩ := by
  rw [← witnessGEquivGCoord_gWitness i, ← map_pow, gWitness_def, ← QuotientGroup.mk_pow,
    witnessGEquivGCoord_mk, gHat_sq]
  ext k <;> simp [Pi.single_apply, Subtype.ext_iff]

theorem gCoord_comm (i j : Fin 8) (hij : i < j) :
    (gCoord i)⁻¹ * (gCoord j)⁻¹ * gCoord i * gCoord j = ⟨0, cBasis35 i j hij⟩ := by
  have hg : ∀ k, projGHatToGCoord (gHat k) = gCoord k := fun k ↦ by ext <;> simp
  have h := congrArg projGHatToGCoord (gHat_comm i j hij)
  simp only [map_mul, map_inv, hg] at h
  rw [h]
  ext k <;> simp

/-- Projection `π : GCoord →* Multiplicative V8` onto the abelianization quotient. -/
def piCoord : GCoord →* Multiplicative V8 where
  toFun x := Multiplicative.ofAdd x.u
  map_one' := rfl
  map_mul' _ _ := rfl
theorem piCoord_def (x : GCoord) : piCoord x = Multiplicative.ofAdd x.u := by rfl
@[simp] theorem piCoord_apply (x : GCoord) : piCoord x = Multiplicative.ofAdd x.u := by rfl

/-- The central subgroup `C' = ker π` in `GCoord`. -/
def centralSubgroup35 : Subgroup GCoord := piCoord.ker
theorem centralSubgroup35_def : centralSubgroup35 = piCoord.ker := by rfl

@[simp] theorem mem_centralSubgroup35_iff (x : GCoord) : x ∈ centralSubgroup35 ↔ x.u = 0 := by
  rw [centralSubgroup35_def, MonoidHom.mem_ker, piCoord_apply]
  exact ⟨fun h ↦ congrArg Multiplicative.toAdd h, fun h ↦ by simp [h]⟩

theorem mem_center_of_u_eq_zero {x : GCoord} (hx : x.u = 0) : x ∈ Subgroup.center GCoord := by
  rw [Subgroup.mem_center_iff]; intro y; ext i <;> simp [hx, add_comm]

theorem centralSubgroup35_le_center : centralSubgroup35 ≤ Subgroup.center GCoord :=
  fun _ hx ↦ mem_center_of_u_eq_zero ((mem_centralSubgroup35_iff _).mp hx)

theorem sq_mem_centralSubgroup35 (x : GCoord) : x ^ 2 ∈ centralSubgroup35 := by
  rw [mem_centralSubgroup35_iff, sq]; ext i; exact zmod2_add_self (x.u i)

theorem sq_mem_center (x : GCoord) : x ^ 2 ∈ Subgroup.center GCoord :=
  centralSubgroup35_le_center (sq_mem_centralSubgroup35 x)

theorem commutator_mem_centralSubgroup35 (x y : GCoord) : ⁅x, y⁆ ∈ centralSubgroup35 := by
  rw [centralSubgroup35_def, MonoidHom.mem_ker, map_commutatorElement]
  exact commutatorElement_eq_one_iff_commute.mpr (CommGroup.mul_comm _ _)

theorem commutator_mem_center (x y : GCoord) : ⁅x, y⁆ ∈ Subgroup.center GCoord :=
  centralSubgroup35_le_center (commutator_mem_centralSubgroup35 x y)

instance instIsNilpotentGCoord : Group.IsNilpotent GCoord :=
  Subgroup.isNilpotent_of_ker_le_center piCoord centralSubgroup35_le_center

theorem gCoord_nilpotencyClass_le_two : Group.nilpotencyClass GCoord ≤ 2 := by
  have hle := Group.nilpotencyClass_le_of_ker_le_center piCoord centralSubgroup35_le_center
  have hV : Group.nilpotencyClass (Multiplicative V8) ≤ 1 := CommGroup.nilpotencyClass_le_one
  omega

instance instIsNilpotentWitnessG : Group.IsNilpotent WitnessG :=
  Group.nilpotent_of_mulEquiv witnessGEquivGCoord.symm

theorem witnessG_nilpotencyClass_le_two : Group.nilpotencyClass WitnessG ≤ 2 := by
  have hle : Group.nilpotencyClass WitnessG ≤ Group.nilpotencyClass GCoord :=
    Group.nilpotencyClass_le_of_surjective witnessGEquivGCoord.symm.toMonoidHom
      witnessGEquivGCoord.symm.surjective
  exact hle.trans gCoord_nilpotencyClass_le_two

/-! ## Relation Graph Vertices, Edge Differences, and Subgroups (Section 4.2) -/

/-- The nine vertices `v_0, …, v_8 ∈ WitnessG` from `eq:vertices`. -/
def vertexW (k : Fin 9) : WitnessG :=
  match k with
  | 0 => 1 | 1 => gWitness 1 * gWitness 3 * gWitness 5 | 2 => gWitness 1 * gWitness 2
  | 3 => gWitness 5 | 4 => gWitness 4 | 5 => gWitness 3
  | 6 => gWitness 2 | 7 => gWitness 1 | 8 => gWitness 0

theorem vertexW_def (k : Fin 9) :
    vertexW k = match k with
      | 0 => 1 | 1 => gWitness 1 * gWitness 3 * gWitness 5 | 2 => gWitness 1 * gWitness 2
      | 3 => gWitness 5 | 4 => gWitness 4 | 5 => gWitness 3
      | 6 => gWitness 2 | 7 => gWitness 1 | 8 => gWitness 0 := by rfl

@[simp] theorem vertexW_0 : vertexW 0 = 1 := by rfl
@[simp] theorem vertexW_1 : vertexW 1 = gWitness 1 * gWitness 3 * gWitness 5 := by rfl
@[simp] theorem vertexW_2 : vertexW 2 = gWitness 1 * gWitness 2 := by rfl
@[simp] theorem vertexW_3 : vertexW 3 = gWitness 5 := by rfl
@[simp] theorem vertexW_4 : vertexW 4 = gWitness 4 := by rfl
@[simp] theorem vertexW_5 : vertexW 5 = gWitness 3 := by rfl
@[simp] theorem vertexW_6 : vertexW 6 = gWitness 2 := by rfl
@[simp] theorem vertexW_7 : vertexW 7 = gWitness 1 := by rfl
@[simp] theorem vertexW_8 : vertexW 8 = gWitness 0 := by rfl

/-- Edge difference `[st] = v_s⁻¹ * v_t` in `WitnessG`. -/
def edgeDiffW (s t : Fin 9) : WitnessG := (vertexW s)⁻¹ * vertexW t
theorem edgeDiffW_def (s t : Fin 9) : edgeDiffW s t = (vertexW s)⁻¹ * vertexW t := by rfl
@[simp] theorem edgeDiffW_apply (s t : Fin 9) :
    edgeDiffW s t = (vertexW s)⁻¹ * vertexW t := by rfl

theorem edgeDiffW_04 : edgeDiffW 0 4 = gWitness 4 := by simp
theorem edgeDiffW_36 : edgeDiffW 3 6 = (gWitness 5)⁻¹ * gWitness 2 := by simp
theorem edgeDiffW_43 : edgeDiffW 4 3 = (gWitness 4)⁻¹ * gWitness 5 := by simp
theorem edgeDiffW_37 : edgeDiffW 3 7 = (gWitness 5)⁻¹ * gWitness 1 := by simp
theorem edgeDiffW_08 : edgeDiffW 0 8 = gWitness 0 := by simp
theorem edgeDiffW_05 : edgeDiffW 0 5 = gWitness 3 := by simp
theorem edgeDiffW_62 : edgeDiffW 6 2 = (gWitness 2)⁻¹ * gWitness 1 * gWitness 2 := by
  simp [mul_assoc]
theorem edgeDiffW_82 : edgeDiffW 8 2 = (gWitness 0)⁻¹ * gWitness 1 * gWitness 2 := by
  simp [mul_assoc]
theorem edgeDiffW_53 : edgeDiffW 5 3 = (gWitness 3)⁻¹ * gWitness 5 := by simp
theorem edgeDiffW_72 : edgeDiffW 7 2 = gWitness 2 := by simp
theorem edgeDiffW_21 : edgeDiffW 2 1 = (gWitness 2)⁻¹ * gWitness 3 * gWitness 5 := by
  simp [mul_assoc]
theorem edgeDiffW_01 : edgeDiffW 0 1 = gWitness 1 * gWitness 3 * gWitness 5 := by simp

/-- Preliminary normal subgroup `B_{x_1} = ⟨[04], [36]⟩`. -/
def Bx1 : Subgroup WitnessG := Subgroup.normalClosure {edgeDiffW 0 4, edgeDiffW 3 6}
/-- Preliminary normal subgroup `B_{x_2} = ⟨[43], [37], [08]⟩`. -/
def Bx2 : Subgroup WitnessG :=
  Subgroup.normalClosure {edgeDiffW 4 3, edgeDiffW 3 7, edgeDiffW 0 8}
/-- Preliminary normal subgroup `B_{x_3} = ⟨[05], [62], [82]⟩`. -/
def Bx3 : Subgroup WitnessG :=
  Subgroup.normalClosure {edgeDiffW 0 5, edgeDiffW 6 2, edgeDiffW 8 2}
/-- Preliminary normal subgroup `B_{x_4} = ⟨[53], [72], [21]⟩`. -/
def Bx4 : Subgroup WitnessG :=
  Subgroup.normalClosure {edgeDiffW 5 3, edgeDiffW 7 2, edgeDiffW 2 1}
/-- Preliminary normal subgroup `B_{y_1} = ⟨[43], [62], [21]⟩`. -/
def By1 : Subgroup WitnessG :=
  Subgroup.normalClosure {edgeDiffW 4 3, edgeDiffW 6 2, edgeDiffW 2 1}
/-- Preliminary normal subgroup `B_{y_2} = ⟨[04], [72], [82]⟩`. -/
def By2 : Subgroup WitnessG :=
  Subgroup.normalClosure {edgeDiffW 0 4, edgeDiffW 7 2, edgeDiffW 8 2}
/-- Preliminary normal subgroup `B_{y_3} = ⟨[53], [36], [08]⟩`. -/
def By3 : Subgroup WitnessG :=
  Subgroup.normalClosure {edgeDiffW 5 3, edgeDiffW 3 6, edgeDiffW 0 8}
/-- Preliminary normal subgroup `B_{y_4} = ⟨[05], [37], [01]⟩`. -/
def By4 : Subgroup WitnessG :=
  Subgroup.normalClosure {edgeDiffW 0 5, edgeDiffW 3 7, edgeDiffW 0 1}

theorem Bx1_def : Bx1 = Subgroup.normalClosure {edgeDiffW 0 4, edgeDiffW 3 6} := by rfl
theorem Bx2_def : Bx2 = Subgroup.normalClosure {edgeDiffW 4 3, edgeDiffW 3 7, edgeDiffW 0 8} := by
  rfl
theorem Bx3_def : Bx3 = Subgroup.normalClosure {edgeDiffW 0 5, edgeDiffW 6 2, edgeDiffW 8 2} := by
  rfl
theorem Bx4_def : Bx4 = Subgroup.normalClosure {edgeDiffW 5 3, edgeDiffW 7 2, edgeDiffW 2 1} := by
  rfl
theorem By1_def : By1 = Subgroup.normalClosure {edgeDiffW 4 3, edgeDiffW 6 2, edgeDiffW 2 1} := by
  rfl
theorem By2_def : By2 = Subgroup.normalClosure {edgeDiffW 0 4, edgeDiffW 7 2, edgeDiffW 8 2} := by
  rfl
theorem By3_def : By3 = Subgroup.normalClosure {edgeDiffW 5 3, edgeDiffW 3 6, edgeDiffW 0 8} := by
  rfl
theorem By4_def : By4 = Subgroup.normalClosure {edgeDiffW 0 5, edgeDiffW 3 7, edgeDiffW 0 1} := by
  rfl

instance instNormalBx1 : Bx1.Normal := by rw [Bx1_def]; exact Subgroup.normalClosure_normal
instance instNormalBx2 : Bx2.Normal := by rw [Bx2_def]; exact Subgroup.normalClosure_normal
instance instNormalBx3 : Bx3.Normal := by rw [Bx3_def]; exact Subgroup.normalClosure_normal
instance instNormalBx4 : Bx4.Normal := by rw [Bx4_def]; exact Subgroup.normalClosure_normal
instance instNormalBy1 : By1.Normal := by rw [By1_def]; exact Subgroup.normalClosure_normal
instance instNormalBy2 : By2.Normal := by rw [By2_def]; exact Subgroup.normalClosure_normal
instance instNormalBy3 : By3.Normal := by rw [By3_def]; exact Subgroup.normalClosure_normal
instance instNormalBy4 : By4.Normal := by rw [By4_def]; exact Subgroup.normalClosure_normal

/-- Auxiliary witness subgroup `N_{a_{23}} = (B_{x_2} ∩ B_{y_2})(B_{x_3} ∩ B_{y_3})`. -/
def Na23 : Subgroup WitnessG := (Bx2 ⊓ By2) ⊔ (Bx3 ⊓ By3)
/-- Witness subgroup `N_{x_1} = B_{x_1}(B_{y_1} ∩ N_{a_{23}})`. -/
def Nx1 : Subgroup WitnessG := Bx1 ⊔ (By1 ⊓ Na23)
/-- Witness subgroup `N_{x_2} = B_{x_2}`. -/
def Nx2 : Subgroup WitnessG := Bx2
/-- Witness subgroup `N_{x_3} = B_{x_3}`. -/
def Nx3 : Subgroup WitnessG := Bx3
/-- Witness subgroup `N_{x_4} = B_{x_4}`. -/
def Nx4 : Subgroup WitnessG := Bx4
/-- Witness subgroup `N_{y_1} = B_{y_1}`. -/
def Ny1 : Subgroup WitnessG := By1
/-- Witness subgroup `N_{y_2} = B_{y_2}`. -/
def Ny2 : Subgroup WitnessG := By2
/-- Witness subgroup `N_{y_3} = B_{y_3}`. -/
def Ny3 : Subgroup WitnessG := By3
/-- Witness subgroup `N_{y_4} = B_{y_4}`. -/
def Ny4 : Subgroup WitnessG := By4
/-- Witness subgroup `N_{q_{12}} = (N_{x_1} ∩ N_{y_2})(N_{y_1} ∩ N_{x_2})`. -/
def Nq12 : Subgroup WitnessG := (Nx1 ⊓ Ny2) ⊔ (Ny1 ⊓ Nx2)
/-- Witness subgroup `N_{q_{34}} = (N_{x_3} ∩ N_{y_4})(N_{y_3} ∩ N_{x_4})`. -/
def Nq34 : Subgroup WitnessG := (Nx3 ⊓ Ny4) ⊔ (Ny3 ⊓ Nx4)
/-- Witness subgroup `N_{q_{13}} = (N_{x_1} ∩ N_{y_3})(N_{y_1} ∩ N_{x_3})`. -/
def Nq13 : Subgroup WitnessG := (Nx1 ⊓ Ny3) ⊔ (Ny1 ⊓ Nx3)
/-- Witness subgroup `N_{q_{24}} = (N_{x_2} ∩ N_{y_4})(N_{y_2} ∩ N_{x_4})`. -/
def Nq24 : Subgroup WitnessG := (Nx2 ⊓ Ny4) ⊔ (Ny2 ⊓ Nx4)
/-- Witness subgroup `N_{q_{23}} = (N_{x_2} ∩ N_{y_3})(N_{y_2} ∩ N_{x_3})`. -/
def Nq23 : Subgroup WitnessG := (Nx2 ⊓ Ny3) ⊔ (Ny2 ⊓ Nx3)
/-- Witness subgroup `N_c = (N_{q_{12}} ∩ N_{q_{34}})(N_{q_{13}} ∩ N_{q_{24}})`. -/
def Nc : Subgroup WitnessG := (Nq12 ⊓ Nq34) ⊔ (Nq13 ⊓ Nq24)
/-- Witness subgroup `N_d = (N_c ∩ N_{q_{23}})(N_{x_4} ∩ N_{y_1})`. -/
def Nd : Subgroup WitnessG := (Nc ⊓ Nq23) ⊔ (Nx4 ⊓ Ny1)

theorem Na23_def : Na23 = (Bx2 ⊓ By2) ⊔ (Bx3 ⊓ By3) := by rfl
theorem Nx1_def : Nx1 = Bx1 ⊔ (By1 ⊓ Na23) := by rfl
theorem Nx2_def : Nx2 = Bx2 := by rfl
theorem Nx3_def : Nx3 = Bx3 := by rfl
theorem Nx4_def : Nx4 = Bx4 := by rfl
theorem Ny1_def : Ny1 = By1 := by rfl
theorem Ny2_def : Ny2 = By2 := by rfl
theorem Ny3_def : Ny3 = By3 := by rfl
theorem Ny4_def : Ny4 = By4 := by rfl
theorem Nq12_def : Nq12 = (Nx1 ⊓ Ny2) ⊔ (Ny1 ⊓ Nx2) := by rfl
theorem Nq34_def : Nq34 = (Nx3 ⊓ Ny4) ⊔ (Ny3 ⊓ Nx4) := by rfl
theorem Nq13_def : Nq13 = (Nx1 ⊓ Ny3) ⊔ (Ny1 ⊓ Nx3) := by rfl
theorem Nq24_def : Nq24 = (Nx2 ⊓ Ny4) ⊔ (Ny2 ⊓ Nx4) := by rfl
theorem Nq23_def : Nq23 = (Nx2 ⊓ Ny3) ⊔ (Ny2 ⊓ Nx3) := by rfl
theorem Nc_def : Nc = (Nq12 ⊓ Nq34) ⊔ (Nq13 ⊓ Nq24) := by rfl
theorem Nd_def : Nd = (Nc ⊓ Nq23) ⊔ (Nx4 ⊓ Ny1) := by rfl

instance instNormalNa23 : Na23.Normal := by rw [Na23_def]; exact Subgroup.sup_normal _ _
instance instNormalNx1 : Nx1.Normal := by rw [Nx1_def]; exact Subgroup.sup_normal _ _
instance instNormalNx2 : Nx2.Normal := by rw [Nx2_def]; exact instNormalBx2
instance instNormalNx3 : Nx3.Normal := by rw [Nx3_def]; exact instNormalBx3
instance instNormalNx4 : Nx4.Normal := by rw [Nx4_def]; exact instNormalBx4
instance instNormalNy1 : Ny1.Normal := by rw [Ny1_def]; exact instNormalBy1
instance instNormalNy2 : Ny2.Normal := by rw [Ny2_def]; exact instNormalBy2
instance instNormalNy3 : Ny3.Normal := by rw [Ny3_def]; exact instNormalBy3
instance instNormalNy4 : Ny4.Normal := by rw [Ny4_def]; exact instNormalBy4
instance instNormalNq12 : Nq12.Normal := by rw [Nq12_def]; exact Subgroup.sup_normal _ _
instance instNormalNq34 : Nq34.Normal := by rw [Nq34_def]; exact Subgroup.sup_normal _ _
instance instNormalNq13 : Nq13.Normal := by rw [Nq13_def]; exact Subgroup.sup_normal _ _
instance instNormalNq24 : Nq24.Normal := by rw [Nq24_def]; exact Subgroup.sup_normal _ _
instance instNormalNq23 : Nq23.Normal := by rw [Nq23_def]; exact Subgroup.sup_normal _ _
instance instNormalNc : Nc.Normal := by rw [Nc_def]; exact Subgroup.sup_normal _ _
instance instNormalNd : Nd.Normal := by rw [Nd_def]; exact Subgroup.sup_normal _ _

theorem Na23_coe_eq_mul : (Na23 : Set WitnessG) =
    ((Bx2 ⊓ By2 : Subgroup WitnessG) : Set WitnessG) *
      ((Bx3 ⊓ By3 : Subgroup WitnessG) : Set WitnessG) := by
  rw [Na23_def]; exact Subgroup.mul_normal _ _
theorem Nx1_coe_eq_mul : (Nx1 : Set WitnessG) =
    (Bx1 : Set WitnessG) * ((By1 ⊓ Na23 : Subgroup WitnessG) : Set WitnessG) := by
  rw [Nx1_def]; exact Subgroup.mul_normal _ _
theorem Nq12_coe_eq_mul : (Nq12 : Set WitnessG) =
    ((Nx1 ⊓ Ny2 : Subgroup WitnessG) : Set WitnessG) *
      ((Ny1 ⊓ Nx2 : Subgroup WitnessG) : Set WitnessG) := by
  rw [Nq12_def]; exact Subgroup.mul_normal _ _
theorem Nq34_coe_eq_mul : (Nq34 : Set WitnessG) =
    ((Nx3 ⊓ Ny4 : Subgroup WitnessG) : Set WitnessG) *
      ((Ny3 ⊓ Nx4 : Subgroup WitnessG) : Set WitnessG) := by
  rw [Nq34_def]; exact Subgroup.mul_normal _ _
theorem Nq13_coe_eq_mul : (Nq13 : Set WitnessG) =
    ((Nx1 ⊓ Ny3 : Subgroup WitnessG) : Set WitnessG) *
      ((Ny1 ⊓ Nx3 : Subgroup WitnessG) : Set WitnessG) := by
  rw [Nq13_def]; exact Subgroup.mul_normal _ _
theorem Nq24_coe_eq_mul : (Nq24 : Set WitnessG) =
    ((Nx2 ⊓ Ny4 : Subgroup WitnessG) : Set WitnessG) *
      ((Ny2 ⊓ Nx4 : Subgroup WitnessG) : Set WitnessG) := by
  rw [Nq24_def]; exact Subgroup.mul_normal _ _
theorem Nq23_coe_eq_mul : (Nq23 : Set WitnessG) =
    ((Nx2 ⊓ Ny3 : Subgroup WitnessG) : Set WitnessG) *
      ((Ny2 ⊓ Nx3 : Subgroup WitnessG) : Set WitnessG) := by
  rw [Nq23_def]; exact Subgroup.mul_normal _ _
theorem Nc_coe_eq_mul : (Nc : Set WitnessG) =
    ((Nq12 ⊓ Nq34 : Subgroup WitnessG) : Set WitnessG) *
      ((Nq13 ⊓ Nq24 : Subgroup WitnessG) : Set WitnessG) := by
  rw [Nc_def]; exact Subgroup.mul_normal _ _
theorem Nd_coe_eq_mul : (Nd : Set WitnessG) =
    ((Nc ⊓ Nq23 : Subgroup WitnessG) : Set WitnessG) *
      ((Nx4 ⊓ Ny1 : Subgroup WitnessG) : Set WitnessG) := by
  rw [Nd_def]; exact Subgroup.mul_normal _ _

end Papers.arxiv_2608_09543
