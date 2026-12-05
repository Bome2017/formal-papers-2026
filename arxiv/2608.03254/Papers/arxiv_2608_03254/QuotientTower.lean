module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, "Cyclic-by-abelian
   counterexamples to the second and third Zassenhaus conjectures", arXiv:2608.03254v1,
   https://arxiv.org/abs/2608.03254v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03254.DefiningGroups

/-!
# Quotient Tower and Automorphism `σ` for Verbeken's Counterexamples

This module constructs the involutive automorphism `σ` of `VerbekenGroup r`, the quotient groups
`G3Group r`, `G5Group r`, and `HGroup r`, their canonical projections and quotient
identifications, and the induced involutions `sigmaG3`, `sigmaG5`, and `sigmaH` from Section 3 of
Brecht F. Verbeken's paper (`arXiv:2608.03254v1`).

## Main declarations

- `Papers.«arxiv-2608.03254».sigma`, `Papers.«arxiv-2608.03254».G3Group`,
  `Papers.«arxiv-2608.03254».G5Group`, `Papers.«arxiv-2608.03254».HGroup`.
- `Papers.«arxiv-2608.03254».toG3Hom`, `Papers.«arxiv-2608.03254».toG5Hom`,
  `Papers.«arxiv-2608.03254».toHHom`, `Papers.«arxiv-2608.03254».g3ToHHom`,
  `Papers.«arxiv-2608.03254».g5ToHHom`, `Papers.«arxiv-2608.03254».hToWHom`.
- `Papers.«arxiv-2608.03254».g3NSubgroup`, `Papers.«arxiv-2608.03254».g5MSubgroup`,
  `Papers.«arxiv-2608.03254».hQSubgroup`, `Papers.«arxiv-2608.03254».quotientMSubgroupEquivG3`,
  `Papers.«arxiv-2608.03254».quotientNSubgroupEquivG5`,
  `Papers.«arxiv-2608.03254».quotientMNSubgroupEquivH`,
  `Papers.«arxiv-2608.03254».g3QuotientNSubgroupEquivH`,
  `Papers.«arxiv-2608.03254».g5QuotientMSubgroupEquivH`,
  `Papers.«arxiv-2608.03254».hQuotientQSubgroupEquivW`.
- `Papers.«arxiv-2608.03254».sigmaG3`, `Papers.«arxiv-2608.03254».sigmaG5`,
  `Papers.«arxiv-2608.03254».sigmaH`.

## Source correspondence (`arXiv:2608.03254v1`)

- `\eqref{eq:sigma}`, `\eqref{eq:quotientgroups}`: `sigma`, `G3Group`, `G5Group`, `HGroup`,
  `toG3Hom`, `toG5Hom`, `toHHom`, `g3ToHHom`, `g5ToHHom`, `hToWHom`,
  `quotientMSubgroupEquivG3`, `quotientNSubgroupEquivG5`, `quotientMNSubgroupEquivH`,
  `g3QuotientNSubgroupEquivH`, `g5QuotientMSubgroupEquivH`, `hQuotientQSubgroupEquivW`,
  `sigmaG3`, `sigmaG5`, `sigmaH`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03254

private def liftDeltaAut {A : Type*} [Group A] {φ : W →* MulAut A}
    (hφ : ∀ y, φ (delta y) = φ y) : MulAut (A ⋊[φ] W) :=
  SemidirectProduct.congr (MulEquiv.refl A) delta fun y ↦ by ext a : 1; simp [hφ]

/-- Involutive automorphism `σ` of `VerbekenGroup r` sending `(f, y) ↦ (f, δ y)`. -/
def sigma (r : ℕ) : MulAut (VerbekenGroup r) := liftDeltaAut (fAction_delta r)
@[simp] theorem sigma_left (r : ℕ) (x : VerbekenGroup r) : (sigma r x).left = x.left := by rfl
@[simp] theorem sigma_right (r : ℕ) (x : VerbekenGroup r) :
    (sigma r x).right = delta x.right := by rfl
@[simp] theorem sigma_mul_self (r : ℕ) : sigma r * sigma r = 1 := by
  ext x <;> simp [MulAut.mul_apply]
@[simp] theorem sigma_symm (r : ℕ) : (sigma r).symm = sigma r := by
  ext x <;> simp [sigma, liftDeltaAut]
/-- `sigma r = (sigma r).symm`. -/
theorem sigma_eq_symm (r : ℕ) : sigma r = (sigma r).symm := (sigma_symm r).symm
@[simp] theorem sigma_mElem (r : ℕ) : sigma r (mElem r) = mElem r := by ext <;> simp [mElem_def]
@[simp] theorem sigma_nElem (r : ℕ) : sigma r (nElem r) = nElem r := by ext <;> simp [nElem_def]
@[simp] theorem sigma_qElem (r : ℕ) : sigma r (qElem r) = qElem r := by ext <;> simp [qElem_def]
@[simp] theorem sigma_wElem (r : ℕ) : sigma r (wElem r) = wElem r := by ext <;> simp [wElem_def]
@[simp] theorem sigma_bElem (r : ℕ) : sigma r (bElem r) = bElem r := by ext <;> simp [bElem_def]
@[simp] theorem sigma_zElem (r : ℕ) : sigma r (zElem r) = zElem r := by ext <;> simp [zElem_def]
@[simp] theorem sigma_cElem (r : ℕ) : sigma r (cElem r) = zElem r * cElem r := by
  ext <;> simp [cElem_def, zElem_def]

/-- Diagonal action of `W` on `NGroup × QGroup r` for `G₃ = G / M`. -/
def g3Action (r : ℕ) : W →* MulAut (NGroup × QGroup r) :=
  liftFromW (prodAut (commInvAut NGroup) (MulEquiv.refl (QGroup r))) 1
    (prodAut (MulEquiv.refl NGroup) (commInvAut (QGroup r)))
    (by ext x : 1; simp [sq, MulAut.mul_apply]) (one_pow 2)
    (by ext x : 1; simp [sq, MulAut.mul_apply]) (Commute.one_right _)
    (by rw [commute_iff_eq]; ext x : 1; simp [MulAut.mul_apply]) (Commute.one_left _)
@[simp] theorem g3Action_wGen_apply (r : ℕ) (x : NGroup × QGroup r) :
    g3Action r wGen x = (x.1⁻¹, x.2) := by rw [g3Action, liftFromW_wGen]; simp
@[simp] theorem g3Action_bGen (r : ℕ) : g3Action r bGen = 1 := liftFromW_bGen _ _ _ _ _ _ _ _ _
@[simp] theorem g3Action_cGen_apply (r : ℕ) (x : NGroup × QGroup r) :
    g3Action r cGen x = (x.1, x.2⁻¹) := by rw [g3Action, liftFromW_cGen]; simp
@[simp] theorem g3Action_apply_inv (r : ℕ) (y : W) : (g3Action r y)⁻¹ = g3Action r y :=
  liftFromW_inv_eq _ _ _ _ _ _ _ _ _ y
@[simp] theorem g3Action_inv (r : ℕ) (y : W) : g3Action r y⁻¹ = g3Action r y := by
  rw [map_inv, g3Action_apply_inv]
@[simp] theorem g3Action_delta (r : ℕ) (y : W) : g3Action r (delta y) = g3Action r y :=
  liftFromW_delta _ _ _ _ _ _ _ _ _ y

/-- Diagonal action of `W` on `MGroup × QGroup r` for `G₅ = G / N`. -/
def g5Action (r : ℕ) : W →* MulAut (MGroup × QGroup r) :=
  liftFromW (prodAut (commInvAut MGroup) (MulEquiv.refl (QGroup r))) 1
    (prodAut (commInvAut MGroup) (commInvAut (QGroup r)))
    (by ext x : 1; simp [sq, MulAut.mul_apply]) (one_pow 2)
    (by ext x : 1; simp [sq, MulAut.mul_apply]) (Commute.one_right _)
    (by rw [commute_iff_eq]; ext x : 1; simp [MulAut.mul_apply]) (Commute.one_left _)
@[simp] theorem g5Action_wGen_apply (r : ℕ) (x : MGroup × QGroup r) :
    g5Action r wGen x = (x.1⁻¹, x.2) := by rw [g5Action, liftFromW_wGen]; simp
@[simp] theorem g5Action_bGen (r : ℕ) : g5Action r bGen = 1 := liftFromW_bGen _ _ _ _ _ _ _ _ _
@[simp] theorem g5Action_cGen_apply (r : ℕ) (x : MGroup × QGroup r) :
    g5Action r cGen x = (x.1⁻¹, x.2⁻¹) := by rw [g5Action, liftFromW_cGen]; simp
@[simp] theorem g5Action_apply_inv (r : ℕ) (y : W) : (g5Action r y)⁻¹ = g5Action r y :=
  liftFromW_inv_eq _ _ _ _ _ _ _ _ _ y
@[simp] theorem g5Action_inv (r : ℕ) (y : W) : g5Action r y⁻¹ = g5Action r y := by
  rw [map_inv, g5Action_apply_inv]
@[simp] theorem g5Action_delta (r : ℕ) (y : W) : g5Action r (delta y) = g5Action r y :=
  liftFromW_delta _ _ _ _ _ _ _ _ _ y

/-- Action of `W` on `QGroup r` for `H = G / MN`. -/
def hAction (r : ℕ) : W →* MulAut (QGroup r) :=
  liftFromW 1 1 (commInvAut (QGroup r)) (one_pow 2) (one_pow 2)
    (by ext x : 1; simp [sq, MulAut.mul_apply]) (Commute.one_left _) (Commute.one_left _)
    (Commute.one_left _)
@[simp] theorem hAction_wGen (r : ℕ) : hAction r wGen = 1 := liftFromW_wGen _ _ _ _ _ _ _ _ _
@[simp] theorem hAction_bGen (r : ℕ) : hAction r bGen = 1 := liftFromW_bGen _ _ _ _ _ _ _ _ _
@[simp] theorem hAction_cGen_apply (r : ℕ) (q : QGroup r) :
    hAction r cGen q = q⁻¹ := by rw [hAction, liftFromW_cGen]; simp
@[simp] theorem hAction_apply_inv (r : ℕ) (y : W) : (hAction r y)⁻¹ = hAction r y :=
  liftFromW_inv_eq _ _ _ _ _ _ _ _ _ y
@[simp] theorem hAction_inv (r : ℕ) (y : W) : hAction r y⁻¹ = hAction r y := by
  rw [map_inv, hAction_apply_inv]
@[simp] theorem hAction_delta (r : ℕ) (y : W) : hAction r (delta y) = hAction r y :=
  liftFromW_delta _ _ _ _ _ _ _ _ _ y

/-- Quotient group `G₃ = (N × Q) ⋊ W` (`G_r / M`). -/
@[reducible, expose] def G3Group (r : ℕ) : Type := (NGroup × QGroup r) ⋊[g3Action r] W
/-- Finite enumeration on `G3Group r` for `[NeZero r]`. -/
instance instFintypeG3Group (r : ℕ) [NeZero r] : Fintype (G3Group r) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
/-- Finiteness instance on `G3Group r` for `[NeZero r]`. -/
instance instFiniteG3Group (r : ℕ) [NeZero r] : Finite (G3Group r) :=
  Finite.of_fintype (G3Group r)

/-- Quotient group `G₅ = (M × Q) ⋊ W` (`G_r / N`). -/
@[reducible, expose] def G5Group (r : ℕ) : Type := (MGroup × QGroup r) ⋊[g5Action r] W
/-- Finite enumeration on `G5Group r` for `[NeZero r]`. -/
instance instFintypeG5Group (r : ℕ) [NeZero r] : Fintype (G5Group r) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
/-- Finiteness instance on `G5Group r` for `[NeZero r]`. -/
instance instFiniteG5Group (r : ℕ) [NeZero r] : Finite (G5Group r) :=
  Finite.of_fintype (G5Group r)

/-- Quotient group `H = Q ⋊ W` (`G_r / MN`). -/
@[reducible, expose] def HGroup (r : ℕ) : Type := QGroup r ⋊[hAction r] W
/-- Finite enumeration on `HGroup r` for `[NeZero r]`. -/
instance instFintypeHGroup (r : ℕ) [NeZero r] : Fintype (HGroup r) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
/-- Finiteness instance on `HGroup r` for `[NeZero r]`. -/
instance instFiniteHGroup (r : ℕ) [NeZero r] : Finite (HGroup r) :=
  Finite.of_fintype (HGroup r)

/-- Surjective projection `G_r →* G₃` killing `M`. -/
def toG3Hom (r : ℕ) : VerbekenGroup r →* G3Group r :=
  SemidirectProduct.map (MonoidHom.snd MGroup (NGroup × QGroup r)) (MonoidHom.id W)
    (w_hom_eq_of_gens _ (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp))
@[simp] theorem toG3Hom_left (r : ℕ) (x : VerbekenGroup r) : (toG3Hom r x).left = x.left.2 := by rfl
@[simp] theorem toG3Hom_right (r : ℕ) (x : VerbekenGroup r) :
    (toG3Hom r x).right = x.right := by rfl
/-- `toG3Hom r` is surjective. -/
theorem toG3Hom_surjective (r : ℕ) : Function.Surjective (toG3Hom r) :=
  fun x ↦ ⟨⟨(1, x.left), x.right⟩, by ext <;> simp⟩
@[simp] theorem ker_toG3Hom (r : ℕ) : (toG3Hom r).ker = mSubgroup r := by
  ext x; simp [MonoidHom.mem_ker, SemidirectProduct.ext_iff, Prod.ext_iff, and_assoc]

/-- Surjective projection `G_r →* G₅` killing `N`. -/
def toG5Hom (r : ℕ) : VerbekenGroup r →* G5Group r :=
  SemidirectProduct.map
    { toFun := fun f ↦ (f.1, f.2.2), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    (MonoidHom.id W) (w_hom_eq_of_gens _ (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp))
@[simp] theorem toG5Hom_left (r : ℕ) (x : VerbekenGroup r) :
    (toG5Hom r x).left = (x.left.1, x.left.2.2) := by rfl
@[simp] theorem toG5Hom_right (r : ℕ) (x : VerbekenGroup r) :
    (toG5Hom r x).right = x.right := by rfl
/-- `toG5Hom r` is surjective. -/
theorem toG5Hom_surjective (r : ℕ) : Function.Surjective (toG5Hom r) :=
  fun x ↦ ⟨⟨(x.left.1, 1, x.left.2), x.right⟩, by ext <;> simp⟩
@[simp] theorem ker_toG5Hom (r : ℕ) : (toG5Hom r).ker = nSubgroup r := by
  ext x; simp [MonoidHom.mem_ker, SemidirectProduct.ext_iff, Prod.ext_iff, and_assoc]

/-- Surjective projection `G_r →* H` killing `MN`. -/
def toHHom (r : ℕ) : VerbekenGroup r →* HGroup r :=
  SemidirectProduct.map { toFun := fun f ↦ f.2.2, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    (MonoidHom.id W) (w_hom_eq_of_gens _ (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp))
@[simp] theorem toHHom_left (r : ℕ) (x : VerbekenGroup r) :
    (toHHom r x).left = x.left.2.2 := by rfl
@[simp] theorem toHHom_right (r : ℕ) (x : VerbekenGroup r) : (toHHom r x).right = x.right := by rfl
/-- `toHHom r` is surjective. -/
theorem toHHom_surjective (r : ℕ) : Function.Surjective (toHHom r) :=
  fun x ↦ ⟨⟨(1, 1, x.left), x.right⟩, by ext <;> simp⟩
@[simp] theorem ker_toHHom (r : ℕ) : (toHHom r).ker = mnSubgroup r := by
  ext x; simp [MonoidHom.mem_ker, SemidirectProduct.ext_iff]

/-- Surjective projection `G₃ →* H` killing `N`. -/
def g3ToHHom (r : ℕ) : G3Group r →* HGroup r :=
  SemidirectProduct.map (MonoidHom.snd NGroup (QGroup r)) (MonoidHom.id W)
    (w_hom_eq_of_gens _ (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp))
@[simp] theorem g3ToHHom_left (r : ℕ) (x : G3Group r) : (g3ToHHom r x).left = x.left.2 := by rfl
@[simp] theorem g3ToHHom_right (r : ℕ) (x : G3Group r) : (g3ToHHom r x).right = x.right := by rfl
/-- `g3ToHHom r` is surjective. -/
theorem g3ToHHom_surjective (r : ℕ) : Function.Surjective (g3ToHHom r) :=
  fun x ↦ ⟨⟨(1, x.left), x.right⟩, by ext <;> simp⟩

/-- Surjective projection `G₅ →* H` killing `M`. -/
def g5ToHHom (r : ℕ) : G5Group r →* HGroup r :=
  SemidirectProduct.map (MonoidHom.snd MGroup (QGroup r)) (MonoidHom.id W)
    (w_hom_eq_of_gens _ (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp))
@[simp] theorem g5ToHHom_left (r : ℕ) (x : G5Group r) : (g5ToHHom r x).left = x.left.2 := by rfl
@[simp] theorem g5ToHHom_right (r : ℕ) (x : G5Group r) : (g5ToHHom r x).right = x.right := by rfl
/-- `g5ToHHom r` is surjective. -/
theorem g5ToHHom_surjective (r : ℕ) : Function.Surjective (g5ToHHom r) :=
  fun x ↦ ⟨⟨(1, x.left), x.right⟩, by ext <;> simp⟩

/-- Surjective projection `H →* W` killing `Q`. -/
def hToWHom (r : ℕ) : HGroup r →* W := SemidirectProduct.rightHom
@[simp] theorem hToWHom_apply (r : ℕ) (x : HGroup r) : hToWHom r x = x.right := by rfl
/-- `hToWHom r` is surjective. -/
theorem hToWHom_surjective (r : ℕ) : Function.Surjective (hToWHom r) :=
  SemidirectProduct.rightHom_surjective

@[simp] theorem g3ToHHom_comp_toG3Hom (r : ℕ) : (g3ToHHom r).comp (toG3Hom r) = toHHom r := by
  ext x <;> simp
@[simp] theorem g3ToHHom_toG3Hom (r : ℕ) (x : VerbekenGroup r) :
    g3ToHHom r (toG3Hom r x) = toHHom r x := by ext <;> simp
@[simp] theorem g5ToHHom_comp_toG5Hom (r : ℕ) : (g5ToHHom r).comp (toG5Hom r) = toHHom r := by
  ext x <;> simp
@[simp] theorem g5ToHHom_toG5Hom (r : ℕ) (x : VerbekenGroup r) :
    g5ToHHom r (toG5Hom r x) = toHHom r x := by ext <;> simp

/-- Normal subgroup `N ◁ G₃` (`ker (g3ToHHom r)`). -/
def g3NSubgroup (r : ℕ) : Subgroup (G3Group r) := (g3ToHHom r).ker
theorem g3NSubgroup_def (r : ℕ) : g3NSubgroup r = (g3ToHHom r).ker := by rfl
/-- `g3NSubgroup r` is normal in `G3Group r`. -/
instance instNormalG3NSubgroup (r : ℕ) : (g3NSubgroup r).Normal := (g3ToHHom r).normal_ker
@[simp, grind =] theorem mem_g3NSubgroup_iff (r : ℕ) (x : G3Group r) :
    x ∈ g3NSubgroup r ↔ x.left.2 = 1 ∧ x.right = 1 := by
  simp [g3NSubgroup_def, MonoidHom.mem_ker, SemidirectProduct.ext_iff]
/-- `g3NSubgroup r ≤ G₃` has cardinality `3`. -/
theorem natCard_g3NSubgroup (r : ℕ) : Nat.card (g3NSubgroup r) = 3 := by
  rw [natCard_subgroup_of_retract (g3NSubgroup r) (fun n : NGroup ↦ SemidirectProduct.inl (n, 1))
    (fun x ↦ x.left.1) (by simp) (fun _ ↦ rfl) (fun x hx ↦ by
      rcases (mem_g3NSubgroup_iff r x).mp hx with ⟨h1, h2⟩; ext <;> simp [h1, h2]),
    Nat.card_eq_fintype_card]; decide
@[simp] theorem map_toG3Hom_nSubgroup (r : ℕ) :
    Subgroup.map (toG3Hom r) (nSubgroup r) = g3NSubgroup r := by
  ext x; simp only [Subgroup.mem_map, mem_nSubgroup_iff, mem_g3NSubgroup_iff]
  exact ⟨fun ⟨a, ⟨_, h2, h3⟩, ha⟩ ↦ by subst ha; exact ⟨h2, h3⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨(1, x.left.1, 1), 1⟩, by simp, by ext <;> simp [h1, h2]⟩⟩

/-- Normal subgroup `M ◁ G₅` (`ker (g5ToHHom r)`). -/
def g5MSubgroup (r : ℕ) : Subgroup (G5Group r) := (g5ToHHom r).ker
theorem g5MSubgroup_def (r : ℕ) : g5MSubgroup r = (g5ToHHom r).ker := by rfl
/-- `g5MSubgroup r` is normal in `G5Group r`. -/
instance instNormalG5MSubgroup (r : ℕ) : (g5MSubgroup r).Normal := (g5ToHHom r).normal_ker
@[simp, grind =] theorem mem_g5MSubgroup_iff (r : ℕ) (x : G5Group r) :
    x ∈ g5MSubgroup r ↔ x.left.2 = 1 ∧ x.right = 1 := by
  simp [g5MSubgroup_def, MonoidHom.mem_ker, SemidirectProduct.ext_iff]
/-- `g5MSubgroup r ≤ G₅` has cardinality `5`. -/
theorem natCard_g5MSubgroup (r : ℕ) : Nat.card (g5MSubgroup r) = 5 := by
  rw [natCard_subgroup_of_retract (g5MSubgroup r) (fun m : MGroup ↦ SemidirectProduct.inl (m, 1))
    (fun x ↦ x.left.1) (by simp) (fun _ ↦ rfl) (fun x hx ↦ by
      rcases (mem_g5MSubgroup_iff r x).mp hx with ⟨h1, h2⟩; ext <;> simp [h1, h2]),
    Nat.card_eq_fintype_card]; decide
@[simp] theorem map_toG5Hom_mSubgroup (r : ℕ) :
    Subgroup.map (toG5Hom r) (mSubgroup r) = g5MSubgroup r := by
  ext x; simp only [Subgroup.mem_map, mem_mSubgroup_iff, mem_g5MSubgroup_iff]
  exact ⟨fun ⟨a, ⟨_, h2, h3⟩, ha⟩ ↦ by subst ha; exact ⟨h2, h3⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨(x.left.1, 1, 1), 1⟩, by simp, by ext <;> simp [h1, h2]⟩⟩

/-- Normal subgroup `Q ◁ H` (`ker (hToWHom r)`). -/
def hQSubgroup (r : ℕ) : Subgroup (HGroup r) := (hToWHom r).ker
theorem hQSubgroup_def (r : ℕ) : hQSubgroup r = (hToWHom r).ker := by rfl
/-- `hQSubgroup r` is normal in `HGroup r`. -/
instance instNormalHQSubgroup (r : ℕ) : (hQSubgroup r).Normal := (hToWHom r).normal_ker
@[simp, grind =] theorem mem_hQSubgroup_iff (r : ℕ) (x : HGroup r) :
    x ∈ hQSubgroup r ↔ x.right = 1 := by simp [hQSubgroup_def, MonoidHom.mem_ker]
/-- `hQSubgroup r ≤ H` has cardinality `r` when `r ≠ 0`. -/
theorem natCard_hQSubgroup (r : ℕ) [NeZero r] : Nat.card (hQSubgroup r) = r := by
  rw [natCard_subgroup_of_retract (hQSubgroup r) (fun q : QGroup r ↦ SemidirectProduct.inl q)
    (fun x ↦ x.left) (by simp) (fun _ ↦ rfl) (fun x hx ↦ by
      ext <;> simp [(mem_hQSubgroup_iff r x).mp hx]),
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-- Canonical isomorphism `(G_r ⧸ M) ≃* G₃`. -/
noncomputable def quotientMSubgroupEquivG3 (r : ℕ) :
    (VerbekenGroup r ⧸ mSubgroup r) ≃* G3Group r :=
  quotientEquivOfKerEq (toG3Hom r) (toG3Hom_surjective r) (mSubgroup r) (ker_toG3Hom r)
@[simp] theorem quotientMSubgroupEquivG3_mk (r : ℕ) (x : VerbekenGroup r) :
    quotientMSubgroupEquivG3 r (QuotientGroup.mk x) = toG3Hom r x :=
  quotientEquivOfKerEq_mk _ _ _ _ x
/-- Canonical isomorphism `(G_r ⧸ N) ≃* G₅`. -/
noncomputable def quotientNSubgroupEquivG5 (r : ℕ) :
    (VerbekenGroup r ⧸ nSubgroup r) ≃* G5Group r :=
  quotientEquivOfKerEq (toG5Hom r) (toG5Hom_surjective r) (nSubgroup r) (ker_toG5Hom r)
@[simp] theorem quotientNSubgroupEquivG5_mk (r : ℕ) (x : VerbekenGroup r) :
    quotientNSubgroupEquivG5 r (QuotientGroup.mk x) = toG5Hom r x :=
  quotientEquivOfKerEq_mk _ _ _ _ x
/-- Canonical isomorphism `(G_r ⧸ MN) ≃* H`. -/
noncomputable def quotientMNSubgroupEquivH (r : ℕ) :
    (VerbekenGroup r ⧸ mnSubgroup r) ≃* HGroup r :=
  quotientEquivOfKerEq (toHHom r) (toHHom_surjective r) (mnSubgroup r) (ker_toHHom r)
@[simp] theorem quotientMNSubgroupEquivH_mk (r : ℕ) (x : VerbekenGroup r) :
    quotientMNSubgroupEquivH r (QuotientGroup.mk x) = toHHom r x :=
  quotientEquivOfKerEq_mk _ _ _ _ x
/-- Canonical isomorphism `(G₃ ⧸ N) ≃* H`. -/
noncomputable def g3QuotientNSubgroupEquivH (r : ℕ) :
    (G3Group r ⧸ g3NSubgroup r) ≃* HGroup r :=
  quotientEquivOfKerEq (g3ToHHom r) (g3ToHHom_surjective r) (g3NSubgroup r) (g3NSubgroup_def r).symm
@[simp] theorem g3QuotientNSubgroupEquivH_mk (r : ℕ) (x : G3Group r) :
    g3QuotientNSubgroupEquivH r (QuotientGroup.mk x) = g3ToHHom r x :=
  quotientEquivOfKerEq_mk _ _ _ _ x
/-- Canonical isomorphism `(G₅ ⧸ M) ≃* H`. -/
noncomputable def g5QuotientMSubgroupEquivH (r : ℕ) :
    (G5Group r ⧸ g5MSubgroup r) ≃* HGroup r :=
  quotientEquivOfKerEq (g5ToHHom r) (g5ToHHom_surjective r) (g5MSubgroup r) (g5MSubgroup_def r).symm
@[simp] theorem g5QuotientMSubgroupEquivH_mk (r : ℕ) (x : G5Group r) :
    g5QuotientMSubgroupEquivH r (QuotientGroup.mk x) = g5ToHHom r x :=
  quotientEquivOfKerEq_mk _ _ _ _ x
/-- Canonical isomorphism `(H ⧸ Q) ≃* W`. -/
noncomputable def hQuotientQSubgroupEquivW (r : ℕ) :
    (HGroup r ⧸ hQSubgroup r) ≃* W :=
  quotientEquivOfKerEq (hToWHom r) (hToWHom_surjective r) (hQSubgroup r) (hQSubgroup_def r).symm
@[simp] theorem hQuotientQSubgroupEquivW_mk (r : ℕ) (x : HGroup r) :
    hQuotientQSubgroupEquivW r (QuotientGroup.mk x) = hToWHom r x :=
  quotientEquivOfKerEq_mk _ _ _ _ x

/-- Induced involutive automorphism `σ` on `G₃`. -/
def sigmaG3 (r : ℕ) : MulAut (G3Group r) := liftDeltaAut (g3Action_delta r)
@[simp] theorem sigmaG3_left (r : ℕ) (x : G3Group r) : (sigmaG3 r x).left = x.left := by rfl
@[simp] theorem sigmaG3_right (r : ℕ) (x : G3Group r) :
    (sigmaG3 r x).right = delta x.right := by rfl
@[simp] theorem sigmaG3_mul_self (r : ℕ) : sigmaG3 r * sigmaG3 r = 1 := by
  ext x <;> simp [MulAut.mul_apply]
@[simp] theorem sigmaG3_symm (r : ℕ) : (sigmaG3 r).symm = sigmaG3 r := by
  ext x <;> simp [sigmaG3, liftDeltaAut]

/-- Induced involutive automorphism `σ` on `G₅`. -/
def sigmaG5 (r : ℕ) : MulAut (G5Group r) := liftDeltaAut (g5Action_delta r)
@[simp] theorem sigmaG5_left (r : ℕ) (x : G5Group r) : (sigmaG5 r x).left = x.left := by rfl
@[simp] theorem sigmaG5_right (r : ℕ) (x : G5Group r) :
    (sigmaG5 r x).right = delta x.right := by rfl
@[simp] theorem sigmaG5_mul_self (r : ℕ) : sigmaG5 r * sigmaG5 r = 1 := by
  ext x <;> simp [MulAut.mul_apply]
@[simp] theorem sigmaG5_symm (r : ℕ) : (sigmaG5 r).symm = sigmaG5 r := by
  ext x <;> simp [sigmaG5, liftDeltaAut]

/-- Induced involutive automorphism `σ_H` on `H`. -/
def sigmaH (r : ℕ) : MulAut (HGroup r) := liftDeltaAut (hAction_delta r)
@[simp] theorem sigmaH_left (r : ℕ) (x : HGroup r) : (sigmaH r x).left = x.left := by rfl
@[simp] theorem sigmaH_right (r : ℕ) (x : HGroup r) : (sigmaH r x).right = delta x.right := by rfl
@[simp] theorem sigmaH_mul_self (r : ℕ) : sigmaH r * sigmaH r = 1 := by
  ext x <;> simp [MulAut.mul_apply]
@[simp] theorem sigmaH_symm (r : ℕ) : (sigmaH r).symm = sigmaH r := by
  ext x <;> simp [sigmaH, liftDeltaAut]

@[simp] theorem toG3Hom_sigma (r : ℕ) (x : VerbekenGroup r) :
    toG3Hom r (sigma r x) = sigmaG3 r (toG3Hom r x) := by ext <;> simp
@[simp] theorem toG5Hom_sigma (r : ℕ) (x : VerbekenGroup r) :
    toG5Hom r (sigma r x) = sigmaG5 r (toG5Hom r x) := by ext <;> simp
@[simp] theorem toHHom_sigma (r : ℕ) (x : VerbekenGroup r) :
    toHHom r (sigma r x) = sigmaH r (toHHom r x) := by ext <;> simp
@[simp] theorem g3ToHHom_sigmaG3 (r : ℕ) (x : G3Group r) :
    g3ToHHom r (sigmaG3 r x) = sigmaH r (g3ToHHom r x) := by ext <;> simp
@[simp] theorem g5ToHHom_sigmaG5 (r : ℕ) (x : G5Group r) :
    g5ToHHom r (sigmaG5 r x) = sigmaH r (g5ToHHom r x) := by ext <;> simp
/-- `sigmaH r` induces `delta` along `hToWHom r : H →* W`. -/
theorem hToWHom_sigmaH (r : ℕ) (x : HGroup r) :
    hToWHom r (sigmaH r x) = delta (hToWHom r x) := by simp

end Papers.arxiv_2608_03254
